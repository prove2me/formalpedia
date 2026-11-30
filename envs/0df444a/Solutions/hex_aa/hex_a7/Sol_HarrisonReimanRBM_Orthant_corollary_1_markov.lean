-- Prove2me | solution 1 for HarrisonReimanRBM.Orthant.corollary_1_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:06.278474+00:00
-- url     : https://prove2.me/submissions/6ac656d4-b979-44c3-8cd0-2c7772a781b0

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process
import Theorems.hex_cf.hex_6b.Thm_HarrisonReimanRBM_Orthant_theorem_1_shift
import Theorems.hex_10.hex_0d.Thm_HarrisonReimanRBM_Orthant_drifted_bm_shift
import Theorems.hex_4f.hex_c5.Thm_HarrisonReimanRBM_Orthant_drifted_bm_path_law_unique
import Theorems.hex_84.hex_13.Thm_HarrisonReimanRBM_Orthant_future_indep_naturalFiltration
import Theorems.hex_48.hex_88.Thm_HarrisonReimanRBM_Orthant_condExp_indicator_freeze
import Theorems.hex_9c.hex_b3.Thm_HarrisonReimanRBM_Orthant_skorokhod_measurable_functional

open MeasureTheory ProbabilityTheory Reiman84.QueueLength HarrisonReimanRBM.Orthant

namespace RBMMarkovAsm

lemma pair_congr {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} {x x' y z : ℝ → Fin K → ℝ}
    (h : IsReflectionPair Q x y z) (hxx : ∀ u, 0 ≤ u → x u = x' u) :
    IsReflectionPair Q x' y z := by
  obtain ⟨⟨hxc, hx0⟩, hy, hz, heq, hpos, hmono, hcomp⟩ := h
  refine ⟨⟨hxc.congr (fun u hu => (hxx u hu).symm), ?_⟩, hy, hz, ?_, hpos, hmono, hcomp⟩
  · rw [← hxx 0 le_rfl]; exact hx0
  · intro t ht; rw [← hxx t ht]; exact heq t ht

lemma shift_pair {K : ℕ} (hK : 0 < K) {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : IsReflectionMatrix Q)
    {x y z : ℝ → Fin K → ℝ} (h : IsReflectionPair Q x y z) (T : ℝ) (hT : 0 ≤ T) :
    IsReflectionPair Q (shiftX T x z) (shiftY T y) (shiftZ T z) := by
  rcases hT.lt_or_eq with hT | hT
  · exact theorem_1_shift hK Q hQ x y z h T hT
  · subst hT
    have hy0 : y 0 = 0 := h.2.2.2.2.2.1.2
    have hz0 : z 0 = x 0 := by rw [h.2.2.2.1 0 le_rfl, hy0]; simp
    have e1 : shiftX 0 x z = x := by funext u; simp [shiftX, hz0]
    have e2 : shiftY 0 y = y := by funext u; simp [shiftY, hy0]
    have e3 : shiftZ 0 z = z := by funext u; simp [shiftZ]
    rw [e1, e2, e3]; exact h

end RBMMarkovAsm

open RBMMarkovAsm

theorem solution {K : ℕ} (hK : 0 < K) (Q : Matrix (Fin K) (Fin K) ℝ)
    (hQ : IsReflectionMatrix Q) (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.PosSemidef)
    (b : Fin K → ℝ) :
    ∃ κ : ℝ → Kernel (Fin K → ℝ) (Fin K → ℝ), (∀ t, IsMarkovKernel (κ t)) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Y Z : Ω → ℝ → Fin K → ℝ),
        IsBMFrom b A P X → IsRBMConstruction Q X Y Z →
        ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ B : Set (Fin K → ℝ), MeasurableSet B →
          P[Set.indicator {ω | Z ω (s + t) ∈ B} (fun _ => (1 : ℝ)) | naturalFiltration X s]
            =ᵐ[P] fun ω => (κ t (Z ω s) B).toReal := by
  classical
  obtain ⟨Φ, hΦm, hΦad, hΦspec⟩ := skorokhod_measurable_functional hK Q hQ
  let good : Measure (ℝ → Fin K → ℝ) → Prop := fun ν =>
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξ' : Ω' → ℝ → Fin K → ℝ),
      IsDriftedBM b A P' ξ' ∧ ν = P'.map (fun ω u => ξ' ω (max u 0))
  let μ : Measure (ℝ → Fin K → ℝ) :=
    if h : ∃ ν, good ν then h.choose else Measure.dirac 0
  have hclampm : ∀ (Ω' : Type) [MeasurableSpace Ω'] (ξ' : Ω' → ℝ → Fin K → ℝ),
      (∀ t, Measurable (fun ω => ξ' ω t)) →
      Measurable (fun ω (u : ℝ) => ξ' ω (max u 0)) :=
    fun Ω' _ ξ' h => measurable_pi_lambda _ (fun u => h (max u 0))
  have hμprob : IsProbabilityMeasure μ := by
    by_cases h : ∃ ν, good ν
    · simp only [μ, dif_pos h]
      obtain ⟨Ω', _, P', ξ', hBM', heq⟩ := h.choose_spec
      rw [heq]
      have := hBM'.1
      exact Measure.isProbabilityMeasure_map (hclampm Ω' ξ' hBM'.2.1).aemeasurable
    · simp only [μ, dif_neg h]; infer_instance
  have hμ : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (ξ' : Ω' → ℝ → Fin K → ℝ),
      IsDriftedBM b A P' ξ' → P'.map (fun ω u => ξ' ω (max u 0)) = μ := by
    intro Ω' _ P' ξ' hBM'
    have h : ∃ ν, good ν := ⟨_, Ω', inferInstance, P', ξ', hBM', rfl⟩
    simp only [μ, dif_pos h]
    obtain ⟨Ω'', _, P'', ξ'', hBM'', heq⟩ := h.choose_spec
    rw [heq]
    exact drifted_bm_path_law_unique b A P' ξ' P'' ξ'' hBM' hBM''
  let F : ℝ → (Fin K → ℝ) × (ℝ → Fin K → ℝ) → Fin K → ℝ :=
    fun t p => Φ t (fun u => p.1 + p.2 u)
  have hF : ∀ t, Measurable (F t) := by
    intro t
    refine (hΦm t).comp (measurable_pi_lambda _ (fun u => ?_))
    exact measurable_fst.add ((measurable_pi_apply u).comp measurable_snd)
  let κ : ℝ → Kernel (Fin K → ℝ) (Fin K → ℝ) := fun t =>
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ Kernel.const (Fin K → ℝ) μ) (F t)
  have hκ : ∀ t z B, MeasurableSet B → κ t z B = μ {w | F t (z, w) ∈ B} := by
    intro t z B hB
    simp only [κ]
    rw [Kernel.map_apply' _ (hF t) _ hB, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      ((hF t) hB)]
    rfl
  refine ⟨κ, fun t => ?_, ?_⟩
  · exact Kernel.IsMarkovKernel.map _ (hF t)
  intro Ω _ P _ X Y Z hXBM hR s t hs ht B hB
  obtain ⟨X₀, ξ, hX₀m, hX₀pos, hBM, hind, hX⟩ := hXBM
  have hXc : ∀ ω, ContinuousOn (X ω) (Set.Ici 0) := by
    intro ω
    have : X ω = fun t => X₀ ω + ξ ω t := funext (hX ω)
    rw [this]
    exact continuousOn_const.add (hBM.2.2.2.1 ω)
  have hX0 : ∀ ω, X ω 0 = X₀ ω := by intro ω; rw [hX ω 0, hBM.2.2.1 ω, add_zero]
  have hCP : ∀ ω, 0 ≤ X₀ ω → IsCPlus (X ω) := fun ω h => ⟨hXc ω, by rw [hX0]; exact h⟩
  have hnCP : ∀ ω, ¬ 0 ≤ X₀ ω → ¬ IsCPlus (X ω) := fun ω h h' => h (by rw [← hX0]; exact h'.2)
  have hXmeas : ∀ r, Measurable (fun ω => X ω r) := by
    intro r
    have : (fun ω => X ω r) = fun ω => X₀ ω + ξ ω r := funext fun ω => hX ω r
    rw [this]; exact hX₀m.add (hBM.2.1 r)
  have hXF : ∀ r, 0 ≤ r → r ≤ s → Measurable[naturalFiltration X s] (fun ω => X ω r) := by
    intro r hr0 hrs
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun r (_ : r ∈ Set.Icc (0:ℝ) s) =>
      MeasurableSpace.comap (fun ω => X ω r) inferInstance) r ⟨hr0, hrs⟩
  have hm : naturalFiltration X s ≤ (inferInstance : MeasurableSpace Ω) := by
    apply iSup₂_le
    intro r _
    exact measurable_iff_comap_le.1 (hXmeas r)
  -- X as a path is F_s-measurable into the σ-algebra of [0, s]
  have hXpath : @Measurable Ω (ℝ → Fin K → ℝ) (naturalFiltration X s)
      (⨆ r ∈ Set.Icc (0 : ℝ) s,
        MeasurableSpace.comap (fun x : ℝ → Fin K → ℝ => x r) inferInstance) (fun ω => X ω) := by
    rw [measurable_iff_comap_le]
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup₂_le fun r hr => le_iSup₂ (f := fun r (_ : r ∈ Set.Icc (0:ℝ) s) =>
      MeasurableSpace.comap (fun ω => X ω r) inferInstance) r hr
  set U : Ω → Fin K → ℝ := fun ω => Z ω s with hUdef
  have hUeq : ∀ ω, U ω = if 0 ≤ X₀ ω then Φ s (X ω) else 0 := by
    intro ω
    by_cases h0 : 0 ≤ X₀ ω
    · rw [if_pos h0]; exact hΦspec _ _ _ ((hR ω).1 (hCP ω h0)) s hs
    · rw [if_neg h0]; exact ((hR ω).2 (hnCP ω h0) s hs).2
  have hU : Measurable[naturalFiltration X s] U := by
    have : U = fun ω => if 0 ≤ X₀ ω then Φ s (X ω) else 0 := funext hUeq
    rw [this]
    have hset : MeasurableSet[naturalFiltration X s] {ω | 0 ≤ X₀ ω} := by
      have : {ω | 0 ≤ X₀ ω} = {ω | 0 ≤ X ω 0} := by ext ω; simp [hX0]
      rw [this]; exact measurableSet_le measurable_const (hXF 0 le_rfl hs)
    exact Measurable.ite hset ((hΦad s hs).comp hXpath) measurable_const
  set V : Ω → ℝ → Fin K → ℝ := fun ω u => ξ ω (s + max u 0) - ξ ω s with hVdef
  have hV : Measurable V :=
    measurable_pi_lambda _ (fun u => (hBM.2.1 _).sub (hBM.2.1 s))
  have hshift := drifted_bm_shift b A P ξ hBM s hs
  have hlaw : P.map V = μ := hμ Ω P _ hshift
  have hindV := future_indep_naturalFiltration b A P X₀ ξ X hX₀m hBM hind hX s hs
  -- pathwise identity
  have hpath : ∀ᵐ ω ∂P, Z ω (s + t) = F t (U ω, V ω) := by
    filter_upwards [hX₀pos] with ω h0
    have hpair := (hR ω).1 (hCP ω h0)
    have hsh := shift_pair hK hQ hpair s hs
    have hsh' := pair_congr hsh (x' := fun u => U ω + V ω u) (by
      intro u hu
      simp only [shiftX, hUdef, hVdef, hX, max_eq_left hu]
      abel)
    have := hΦspec _ _ _ hsh' t ht
    simpa [shiftZ] using this
  set S : Set ((Fin K → ℝ) × (ℝ → Fin K → ℝ)) := F t ⁻¹' B with hSdef
  have hS : MeasurableSet S := (hF t) hB
  have hind_eq : Set.indicator {ω | Z ω (s + t) ∈ B} (fun _ => (1 : ℝ))
      =ᵐ[P] Set.indicator {ω | (U ω, V ω) ∈ S} (fun _ => (1 : ℝ)) := by
    filter_upwards [hpath] with ω hω
    have : (ω ∈ {ω | Z ω (s + t) ∈ B}) ↔ (ω ∈ {ω | (U ω, V ω) ∈ S}) := by
      simp only [Set.mem_setOf_eq, hSdef, Set.mem_preimage, hω]
    by_cases h : ω ∈ {ω | Z ω (s + t) ∈ B}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.2 h'))]
  refine (condExp_congr_ae hind_eq).trans ?_
  refine (condExp_indicator_freeze P hm hU hV hindV hS).trans ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simp only [hlaw]
  rw [hκ t (U ω) B hB]
  rfl
