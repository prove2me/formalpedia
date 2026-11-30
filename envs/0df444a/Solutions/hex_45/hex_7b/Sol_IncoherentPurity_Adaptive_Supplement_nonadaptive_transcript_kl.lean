-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.nonadaptive_transcript_kl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:11:49.636539+00:00
-- url     : https://prove2.me/submissions/22567f3a-9fa1-4ec3-bb97-cabfb3422c6b

import Definitions.hex_d2.hex_27.Def_IncoherentPurity_Adaptive_Supplement_Testing
import Theorems.hex_01.hex_be.Thm_IncoherentPurity_Adaptive_Supplement_klDiv_compProd_le_lintegral

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive IncoherentPurity.Adaptive.Supplement

namespace NTKAux

variable {d : ℕ} (P : Protocol d)

def updH (n : ℕ) (p : (ℕ → (Unit ⊕ P.Outcome)) × P.Outcome) : ℕ → (Unit ⊕ P.Outcome) :=
  fun i => if i = n then Sum.inr p.2 else p.1 i

lemma measurable_updH (n : ℕ) : Measurable (updH P n) := by
  unfold updH
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = n
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp measurable_fst

/-- outcome-history law of the protocol started from a fixed seed -/
def Tr (ρ : State d) (r : P.Seed) : ℕ → Measure (ℕ → (Unit ⊕ P.Outcome))
  | 0 => Measure.dirac (fun _ => Sum.inl ())
  | n+1 => (Tr ρ r n).bind (fun ω => (P.step n (ρ, (r, ω))).map (fun y => updH P n (ω, y)))

def innerK (n : ℕ) (q : (State d × P.Seed) × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (ℕ → (Unit ⊕ P.Outcome)) :=
  (P.step n (q.1.1, (q.1.2, q.2))).map (fun y => updH P n (q.2, y))

lemma innerK_apply (n : ℕ) (q : (State d × P.Seed) × (ℕ → (Unit ⊕ P.Outcome)))
    (A : Set (ℕ → (Unit ⊕ P.Outcome))) (hA : MeasurableSet A) :
    innerK P n q A = P.step n (q.1.1, (q.1.2, q.2)) {y | updH P n (q.2, y) ∈ A} :=
  Measure.map_apply ((measurable_updH P n).comp measurable_prodMk_left) hA

lemma measurable_innerK (n : ℕ) : Measurable (innerK P n) := by
  have := P.step_markov n
  let κ : Kernel ((State d × P.Seed) × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
    (P.step n).comap (fun q => (q.1.1, (q.1.2, q.2)))
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  have : (fun q => innerK P n q A) = fun q => κ q (Prod.mk q ⁻¹'
      ((fun p : ((State d × P.Seed) × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome =>
        updH P n (p.1.2, p.2)) ⁻¹' A)) := by
    funext q; rw [innerK_apply P n q A hA]; rfl
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left
    (((measurable_updH P n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hA)

lemma measurable_innerK_sec (n : ℕ) (q0 : State d × P.Seed) :
    Measurable (fun ω => innerK P n (q0, ω)) :=
  (measurable_innerK P n).comp (measurable_const.prodMk measurable_id)

lemma Tr_succ (ρ : State d) (r : P.Seed) (n : ℕ) :
    Tr P ρ r (n+1) = (Tr P ρ r n).bind (fun ω => innerK P n ((ρ, r), ω)) := rfl

lemma innerK_prob (n : ℕ) (q) : IsProbabilityMeasure (innerK P n q) := by
  have := P.step_markov n
  unfold innerK
  exact Measure.isProbabilityMeasure_map
    ((measurable_updH P n).comp measurable_prodMk_left).aemeasurable

lemma Tr_prob (ρ : State d) (r : P.Seed) (n : ℕ) : IsProbabilityMeasure (Tr P ρ r n) := by
  induction n with
  | zero => show IsProbabilityMeasure (Measure.dirac _); infer_instance
  | succ n ih =>
    rw [Tr_succ]
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (measurable_innerK_sec P n (ρ, r)).aemeasurable]
    have : ∀ ω, innerK P n ((ρ, r), ω) Set.univ = 1 := fun ω => by
      have := innerK_prob P n ((ρ, r), ω); exact measure_univ
    simp [this]

lemma measurable_Tr (n : ℕ) : Measurable (fun q : State d × P.Seed => Tr P q.1 q.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let κT : Kernel (State d × P.Seed) (ℕ → (Unit ⊕ P.Outcome)) := ⟨fun q => Tr P q.1 q.2 n, ih⟩
    have : IsMarkovKernel κT := ⟨fun q => Tr_prob P q.1 q.2 n⟩
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    have h1 : (fun q : State d × P.Seed => Tr P q.1 q.2 (n+1) A) =
        fun q => ∫⁻ ω, innerK P n (q, ω) A ∂(κT q) := by
      funext q
      rw [Tr_succ, Measure.bind_apply hA (measurable_innerK_sec P n (q.1, q.2)).aemeasurable]
      rfl
    rw [h1]
    exact ((Measure.measurable_coe hA).comp (measurable_innerK P n)).lintegral_kernel_prod_right'


def SK (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (P.step n (ρ,h)).map (fun y => (h.1, fun i => if i = n then Sum.inr y else h.2 i))

lemma SK_apply (n : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)))
    (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) (hA : MeasurableSet A) :
    SK P n ρ h A = P.step n (ρ, h) {y | (h.1, updH P n (h.2, y)) ∈ A} := by
  unfold SK
  exact Measure.map_apply ((measurable_const.prodMk (measurable_updH P n)).comp
    (measurable_const.prodMk measurable_id)) hA

lemma measurable_SK_coe (n : ℕ) (ρ : State d) (A : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))))
    (hA : MeasurableSet A) : Measurable (fun h => SK P n ρ h A) := by
  have := P.step_markov n
  let κ : Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
    (P.step n).comap (fun h => (ρ,h)) (measurable_const.prodMk measurable_id)
  have : (fun h => SK P n ρ h A) = fun h => κ h (Prod.mk h ⁻¹'
      ((fun p : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome =>
        (p.1.1, updH P n (p.1.2, p.2))) ⁻¹' A)) := by
    funext h; rw [SK_apply P n ρ h A hA]; rfl
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left
    (((measurable_fst.comp measurable_fst).prodMk ((measurable_updH P n).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) hA)

lemma measurable_SK (n : ℕ) (ρ : State d) : Measurable (SK P n ρ) :=
  Measure.measurable_of_measurable_coe _ (fun A hA => measurable_SK_coe P n ρ A hA)

lemma transcript_succ (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ (n+1) = (transcriptLaw P ρ n).bind (SK P n ρ) := rfl

lemma Fmap_meas (ρ : State d) (n : ℕ) :
    Measurable (fun r : P.Seed => (Tr P ρ r n).map (fun ω => (r, ω))) := by
  let KT : Kernel P.Seed (ℕ → (Unit ⊕ P.Outcome)) :=
    ⟨fun r => Tr P ρ r n, (measurable_Tr P n).comp (measurable_const.prodMk measurable_id)⟩
  have : IsMarkovKernel KT := ⟨fun r => Tr_prob P ρ r n⟩
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  have : (fun r : P.Seed => (Tr P ρ r n).map (fun ω => (r, ω)) A) =
      fun r => KT r (Prod.mk r ⁻¹' A) := by
    funext r; exact Measure.map_apply measurable_prodMk_left hA
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left hA

lemma transcript_eq (ρ : State d) (n : ℕ) :
    transcriptLaw P ρ n = P.seedLaw.bind (fun r => (Tr P ρ r n).map (fun ω => (r, ω))) := by
  induction n with
  | zero =>
    have : ∀ r : P.Seed, (Tr P ρ r 0).map (fun ω => (r, ω)) =
        Measure.dirac (r, fun _ => (Sum.inl () : Unit ⊕ P.Outcome)) := fun r =>
      Measure.map_dirac' measurable_prodMk_left _
    simp_rw [this]
    exact (Measure.bind_dirac_eq_map P.seedLaw
      (f := fun r : P.Seed => (r, fun _ => (Sum.inl () : Unit ⊕ P.Outcome)))
      (measurable_id.prodMk measurable_const)).symm
  | succ n ih =>
    ext A hA
    rw [transcript_succ, Measure.bind_apply hA (measurable_SK P n ρ).aemeasurable, ih,
      Measure.lintegral_bind (Fmap_meas P ρ n).aemeasurable
        (measurable_SK_coe P n ρ A hA).aemeasurable,
      Measure.bind_apply hA (Fmap_meas P ρ (n+1)).aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [lintegral_map (measurable_SK_coe P n ρ A hA) measurable_prodMk_left,
      Measure.map_apply measurable_prodMk_left hA, Tr_succ,
      Measure.bind_apply (measurable_prodMk_left hA) (measurable_innerK_sec P n (ρ, r)).aemeasurable]
    refine lintegral_congr fun ω => ?_
    rw [SK_apply P n ρ _ A hA, innerK_apply P n _ _ (measurable_prodMk_left hA)]
    rfl


lemma transcript_isProb (ρ : State d) (n : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ n) := by
  induction n with
  | zero =>
    have := P.seed_probability
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ n ih =>
    rw [transcript_succ]
    have := P.step_markov n
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (measurable_SK P n ρ).aemeasurable]
    have h1 : ∀ h, SK P n ρ h Set.univ = 1 := by
      intro h
      rw [SK_apply P n ρ h _ MeasurableSet.univ]
      simp
    simp [h1]

lemma measurable_transcriptLaw (n : ℕ) : Measurable (fun ρ : State d => transcriptLaw P ρ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have := P.step_markov n
    let κT : Kernel (State d) (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
      ⟨fun ρ => transcriptLaw P ρ n, ih⟩
    have : IsMarkovKernel κT := ⟨fun ρ => transcript_isProb P ρ n⟩
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    simp_rw [transcript_succ]
    have h1 : (fun ρ => ((transcriptLaw P ρ n).bind (SK P n ρ)) A) =
        fun ρ => ∫⁻ h, SK P n ρ h A ∂(κT ρ) := by
      funext ρ
      rw [Measure.bind_apply hA (measurable_SK P n ρ).aemeasurable]
      rfl
    rw [h1]
    have hF : Measurable (fun p : State d × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) =>
        SK P n p.1 p.2 A) := by
      have : (fun p : State d × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) => SK P n p.1 p.2 A) =
          fun p => P.step n p (Prod.mk p ⁻¹'
            ((fun q : (State d × (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) × P.Outcome =>
              (q.1.2.1, updH P n (q.1.2.2, q.2))) ⁻¹' A)) := by
        funext p; rw [SK_apply P n p.1 p.2 A hA]; rfl
      rw [this]
      exact Kernel.measurable_kernel_prodMk_left
        (((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_updH P n).comp ((measurable_snd.comp (measurable_snd.comp
            measurable_fst)).prodMk measurable_snd))) hA)
    exact hF.lintegral_kernel_prod_right'

section Joint
variable {V : Type*} [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ]

def J (ρb : V → State d) (n : ℕ) : Measure (V × (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) :=
  μ.bind (fun v => (transcriptLaw P (ρb v) n).map (fun h => (v, h)))

def KV (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    Kernel V (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  ⟨fun v => transcriptLaw P (ρb v) n, (measurable_transcriptLaw P n).comp hρ⟩

instance KV_markov (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    IsMarkovKernel (KV P ρb hρ n) := ⟨fun v => transcript_isProb P (ρb v) n⟩

lemma measurable_Jsec (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    Measurable (fun v => (transcriptLaw P (ρb v) n).map (fun h => (v, h))) := by
  refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
  have : (fun v => (transcriptLaw P (ρb v) n).map (fun h => (v, h)) A) =
      fun v => KV P ρb hρ n v (Prod.mk v ⁻¹' A) := by
    funext v; exact Measure.map_apply measurable_prodMk_left hA
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left hA

lemma J_prob (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    IsProbabilityMeasure (J P μ ρb n) := by
  constructor
  unfold J
  rw [Measure.bind_apply MeasurableSet.univ (measurable_Jsec P ρb hρ n).aemeasurable]
  have : ∀ v, (transcriptLaw P (ρb v) n).map (fun h => (v, h)) Set.univ = 1 := by
    intro v
    have := transcript_isProb P (ρb v) n
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; simp
  simp [this]

omit [IsProbabilityMeasure μ] in
lemma J_snd (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    (J P μ ρb n).map Prod.snd = μ.bind (fun v => transcriptLaw P (ρb v) n) := by
  have hm : Measurable (fun v => transcriptLaw P (ρb v) n) :=
    (measurable_transcriptLaw P n).comp hρ
  ext A hA
  unfold J
  rw [Measure.map_apply measurable_snd hA,
    Measure.bind_apply (measurable_snd hA) (measurable_Jsec P ρb hρ n).aemeasurable,
    Measure.bind_apply hA hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [Measure.map_apply measurable_prodMk_left (measurable_snd hA)]
  rfl

def κk (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    Kernel (V × (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) P.Outcome :=
  (P.step n).comap (fun z => (ρb z.1, z.2)) ((hρ.comp measurable_fst).prodMk measurable_snd)

instance κk_markov (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    IsMarkovKernel (κk P ρb hρ n) := by
  have := P.step_markov n
  unfold κk; infer_instance

def U (n : ℕ) (p : (V × (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))) × P.Outcome) :
    V × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  (p.1.1, (p.1.2.1, updH P n (p.1.2.2, p.2)))

lemma measurable_U (n : ℕ) : Measurable (U P (V := V) n) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_updH P n).comp ((measurable_snd.comp (measurable_snd.comp
        measurable_fst)).prodMk measurable_snd)))

lemma J_succ (ρb : V → State d) (hρ : Measurable ρb) (n : ℕ) :
    J P μ ρb (n+1) = ((J P μ ρb n) ⊗ₘ (κk P ρb hρ n)).map (U P n) := by
  have := J_prob P μ ρb hρ n
  ext A hA
  have hUA : MeasurableSet (U P n ⁻¹' A) := measurable_U P n hA
  have hf : Measurable (fun z => κk P ρb hρ n z (Prod.mk z ⁻¹' (U P n ⁻¹' A))) :=
    Kernel.measurable_kernel_prodMk_left hUA
  rw [Measure.map_apply (measurable_U P n) hA, Measure.compProd_apply hUA]
  unfold J
  rw [Measure.bind_apply hA (measurable_Jsec P ρb hρ (n+1)).aemeasurable,
    Measure.lintegral_bind (measurable_Jsec P ρb hρ n).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [lintegral_map hf measurable_prodMk_left,
    Measure.map_apply measurable_prodMk_left hA, transcript_succ,
    Measure.bind_apply (measurable_prodMk_left hA) (measurable_SK P n (ρb v)).aemeasurable]
  refine lintegral_congr fun h => ?_
  rw [SK_apply P n (ρb v) h _ (measurable_prodMk_left hA)]
  rfl


lemma kl_step_bound (hP : IsNonadaptive P) (ρ₀ ρ₁ : V → State d) (h₀ : Measurable ρ₀)
    (h₁ : Measurable ρ₁) (n : ℕ) (B : ℝ≥0∞)
    (hB : ∀ i r, ∫⁻ v, InformationTheory.klDiv
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₁ v))
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₀ v)) ∂μ ≤ B) :
    ∫⁻ z, InformationTheory.klDiv (κk P ρ₁ h₁ n z) (κk P ρ₀ h₀ n z) ∂(J P μ ρ₁ n) ≤ B := by
  set F : V → P.Seed → ℝ≥0∞ := fun v r => InformationTheory.klDiv
    ((P.measurement n (r, fun _ => Sum.inl ())).born (ρ₁ v))
    ((P.measurement n (r, fun _ => Sum.inl ())).born (ρ₀ v)) with hF
  have hfz : ∀ z : V × (P.Seed × (ℕ → (Unit ⊕ P.Outcome))),
      InformationTheory.klDiv (κk P ρ₁ h₁ n z) (κk P ρ₀ h₀ n z) = F z.1 z.2.1 := by
    intro z
    simp only [κk, Kernel.comap_apply, P.step_eq, hF]
    rw [hP n z.2.1 z.2.2 (fun _ => Sum.inl ())]
  obtain ⟨g, hg, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (J P μ ρ₁ n)
    (fun z => InformationTheory.klDiv (κk P ρ₁ h₁ n z) (κk P ρ₀ h₀ n z))
  rw [hgeq]
  let KT : Kernel (V × P.Seed) (ℕ → (Unit ⊕ P.Outcome)) :=
    ⟨fun p => Tr P (ρ₁ p.1) p.2 n,
      (measurable_Tr P n).comp ((h₁.comp measurable_fst).prodMk measurable_snd)⟩
  have : IsMarkovKernel KT := ⟨fun p => Tr_prob P _ _ n⟩
  let ψ : V × P.Seed → ℝ≥0∞ := fun p => ∫⁻ ω, g (p.1, (p.2, ω)) ∂(KT p)
  have hgm : Measurable (fun q : (V × P.Seed) × (ℕ → (Unit ⊕ P.Outcome)) =>
      g (q.1.1, (q.1.2, q.2))) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hψ : Measurable ψ := hgm.lintegral_kernel_prod_right'
  have hψle : ∀ p, ψ p ≤ F p.1 p.2 := by
    intro p
    calc ψ p ≤ ∫⁻ _, F p.1 p.2 ∂(KT p) :=
          lintegral_mono fun ω => (hgle _).trans_eq (hfz _)
      _ = F p.1 p.2 := by simp
  have heq : ∫⁻ z, g z ∂(J P μ ρ₁ n) = ∫⁻ v, ∫⁻ r, ψ (v, r) ∂P.seedLaw ∂μ := by
    unfold J
    rw [Measure.lintegral_bind (measurable_Jsec P ρ₁ h₁ n).aemeasurable hg.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hgv : Measurable (fun a : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) => g (v, a)) :=
      hg.comp measurable_prodMk_left
    rw [lintegral_map hg measurable_prodMk_left, transcript_eq,
      Measure.lintegral_bind (Fmap_meas P (ρ₁ v) n).aemeasurable hgv.aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [lintegral_map hgv measurable_prodMk_left]
    rfl
  rw [heq]
  have := P.seed_probability
  rw [lintegral_lintegral_swap hψ.aemeasurable]
  calc ∫⁻ r, ∫⁻ v, ψ (v, r) ∂μ ∂P.seedLaw ≤ ∫⁻ _, B ∂P.seedLaw :=
        lintegral_mono fun r => (lintegral_mono fun v => hψle (v, r)).trans (hB n r)
    _ = B := by simp

end Joint
end NTKAux

open NTKAux in
theorem solution {d : ℕ} (P : Protocol d) (hP : IsNonadaptive P)
    {V : Type*} [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ]
    (ρ₀ ρ₁ : V → State d) (h₀ : Measurable ρ₀) (h₁ : Measurable ρ₁) (N : ℕ) (B : ℝ≥0∞)
    (hB : ∀ i r, ∫⁻ v, InformationTheory.klDiv
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₁ v))
        ((P.measurement i (r, fun _ => Sum.inl ())).born (ρ₀ v)) ∂μ ≤ B) :
    InformationTheory.klDiv (μ.bind (fun v => transcriptLaw P (ρ₁ v) N))
        (μ.bind (fun v => transcriptLaw P (ρ₀ v) N)) ≤ N * B := by
  have hJ : ∀ n : ℕ, InformationTheory.klDiv (J P μ ρ₁ n) (J P μ ρ₀ n) ≤ n * B := by
    intro n
    induction n with
    | zero =>
      have hJ0 : J P μ ρ₁ 0 = J P μ ρ₀ 0 := rfl
      have := J_prob P μ ρ₀ h₀ 0
      rw [hJ0, InformationTheory.klDiv_self]; simp
    | succ n ih =>
      have := J_prob P μ ρ₀ h₀ n
      have := J_prob P μ ρ₁ h₁ n
      rw [J_succ P μ ρ₁ h₁ n, J_succ P μ ρ₀ h₀ n]
      calc InformationTheory.klDiv (((J P μ ρ₁ n) ⊗ₘ (κk P ρ₁ h₁ n)).map (U P n))
            (((J P μ ρ₀ n) ⊗ₘ (κk P ρ₀ h₀ n)).map (U P n))
          ≤ InformationTheory.klDiv ((J P μ ρ₁ n) ⊗ₘ (κk P ρ₁ h₁ n))
            ((J P μ ρ₀ n) ⊗ₘ (κk P ρ₀ h₀ n)) :=
            InformationTheory.klDiv_map_le _ _ (measurable_U P n)
        _ = InformationTheory.klDiv (J P μ ρ₁ n) (J P μ ρ₀ n) +
              InformationTheory.klDiv ((J P μ ρ₁ n) ⊗ₘ (κk P ρ₁ h₁ n))
                ((J P μ ρ₁ n) ⊗ₘ (κk P ρ₀ h₀ n)) :=
            InformationTheory.klDiv_compProd_eq_add _ _ _ _
        _ ≤ n * B + B := add_le_add ih ((klDiv_compProd_le_lintegral _ _ _).trans
            (kl_step_bound P μ hP ρ₀ ρ₁ h₀ h₁ n B hB))
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * B := by push_cast; ring
  rw [← J_snd P μ ρ₁ h₁ N, ← J_snd P μ ρ₀ h₀ N]
  have := J_prob P μ ρ₀ h₀ N
  have := J_prob P μ ρ₁ h₁ N
  exact (InformationTheory.klDiv_map_le _ _ measurable_snd).trans (hJ N)
