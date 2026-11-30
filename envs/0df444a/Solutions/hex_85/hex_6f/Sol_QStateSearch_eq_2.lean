-- Prove2me | solution 1 for QStateSearch.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:54.344388+00:00
-- url     : https://prove2.me/submissions/cdd80633-5140-40a6-b969-1eb76a6a75b8

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_44.hex_8f.Def_QStateSearch_bitsBefore
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_8b.hex_fd.Def_QStateSearch_IsMeasurableProverFamily
import Theorems.hex_4b.hex_1f.Thm_QStateSearch_entropy_step

open Matrix MeasureTheory OptimalSpectrum.Entangled

set_option linter.unusedSectionVars false

namespace QStateSearch.QS4E

variable {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- squared norm of a vector -/
noncomputable def nsq (v : Reg D W → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem nsq_eq_re (v : Reg D W → ℂ) : nsq v = (star v ⬝ᵥ v).re := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem nsq_nonneg (v : Reg D W → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem star_mulVec_dot (M : Matrix (Reg D W) (Reg D W) ℂ) (v : Reg D W → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem nsq_unitary (U : Matrix.unitaryGroup (Reg D W) ℂ) (v : Reg D W → ℂ) :
    nsq ((U : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ v) = nsq v := by
  rw [nsq_eq_re, nsq_eq_re, star_mulVec_dot]
  have : (U : Matrix (Reg D W) (Reg D W) ℂ)ᴴ * (U : Matrix (Reg D W) (Reg D W) ℂ) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp U.2)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, one_mulVec]

theorem nsq_kraus {m : ℕ} (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (v : Reg D W → ℂ) :
    ∑ a, nsq (K a *ᵥ v) = nsq v := by
  simp_rw [nsq_eq_re, star_mulVec_dot]
  rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hK, one_mulVec]

theorem ctrlQuery_one : ctrlQuery (W := W) (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext x y
  obtain ⟨c, i, w⟩ := x
  obtain ⟨c', i', w'⟩ := y
  simp only [ctrlQuery, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hw : w = w' <;> by_cases hi : i = i' <;> simp [hc, hw, hi]

/-- Kraus completeness for a step list -/
def KrausOK (l : List (Step D W)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Matrix (Reg D W) (Reg D W) ℂ), Step.vmsg m K ∈ l → ∑ a, (K a)ᴴ * K a = 1

theorem KrausOK.tail {s : Step D W} {l : List (Step D W)} (h : KrausOK (s :: l)) : KrausOK l :=
  fun m K hm => h m K (List.mem_cons_of_mem _ hm)

theorem mem_pT_prefix : ∀ {l : List (Step D W)} {t : ℕ} {h g : List ℕ},
    g ∈ prefixTranscripts l t h → h <+: g
  | [], t, h, g, hg => by simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | .query :: rest, 0, h, g, hg => by simp [prefixTranscripts] at hg; subst hg; exact List.prefix_refl _
  | .query :: rest, t + 1, h, g, hg => by
      simp only [prefixTranscripts] at hg; exact mem_pT_prefix hg
  | .unitary _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts] at hg; exact mem_pT_prefix hg
  | .vmsg m _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append _ _).trans (mem_pT_prefix ha)
  | .pmsg b _ :: rest, t, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
      obtain ⟨a, ha⟩ := hg
      exact (List.prefix_append _ _).trans (mem_pT_prefix ha)

theorem pB_eq_zero : ∀ (l : List (Step D W)) (t : ℕ) (φ : Reg D W → ℂ) (h g : List ℕ),
    g ∉ prefixTranscripts l t h → prefixBranch l t φ h g = 0
  | [], t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_singleton] at hg; simp [prefixBranch, hg]
  | .query :: rest, 0, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_singleton] at hg; simp [prefixBranch, hg]
  | .query :: rest, t + 1, φ, h, g, hg => by
      simp only [prefixTranscripts] at hg; simp only [prefixBranch]; exact pB_eq_zero rest t _ h g hg
  | .unitary _ :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts] at hg; simp only [prefixBranch]; exact pB_eq_zero rest t _ h g hg
  | .vmsg m K :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => pB_eq_zero rest t _ _ g (hg a)
  | .pmsg b U :: rest, t, φ, h, g, hg => by
      simp only [prefixTranscripts, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hg
      simp only [prefixBranch]
      exact Finset.sum_eq_zero fun a _ => pB_eq_zero rest t _ _ g (hg a)

theorem prefix_ext_eq {h g : List ℕ} {a a' : ℕ} (h1 : h ++ [a] <+: g) (h2 : h ++ [a'] <+: g) :
    a = a' := by
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  have := hr1.trans hr2.symm
  simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
    List.cons.injEq] at this
  exact this.1

/-- consistency on an extended prefix: drop structure -/
theorem drop_of_prefix_ext {h g : List ℕ} {a : ℕ} (hp : h ++ [a] <+: g) :
    g.drop h.length = a :: g.drop (h ++ [a]).length := by
  obtain ⟨r, rfl⟩ := hp
  simp

theorem consistent_query (P : Prover) (rest : List (Step D W)) (hp hr : List ℕ) :
    consistent P (.query :: rest) hp hr = consistent P rest hp hr := by
  cases hr <;> simp [consistent]

theorem consistent_unitary (P : Prover) (U : Matrix.unitaryGroup (Reg D W) ℂ) (rest : List (Step D W))
    (hp hr : List ℕ) : consistent P (.unitary U :: rest) hp hr = consistent P rest hp hr := by
  cases hr <;> simp [consistent]

theorem sum_part {l : List (Step D W)} {t n : ℕ} {h g : List ℕ} (F : Fin n → Reg D W → ℂ) (z : Fin n)
    (hg : g ∈ prefixTranscripts l t (h ++ [z.val])) :
    (∑ z' : Fin n, prefixBranch l t (F z') (h ++ [z'.val]) g) = prefixBranch l t (F z) (h ++ [z.val]) g := by
  refine Finset.sum_eq_single z (fun z' _ hz' => pB_eq_zero _ _ _ _ _ (fun hg' => hz' ?_)) (by simp)
  exact Fin.ext (prefix_ext_eq (mem_pT_prefix hg') (mem_pT_prefix hg))

theorem pairwise_part (l : List (Step D W)) (t n : ℕ) (h : List ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun z : Fin n => prefixTranscripts l t (h ++ [z.val])) := by
  intro z _ z' _ hne
  refine Finset.disjoint_left.mpr fun g hg hg' => hne ?_
  exact Fin.ext (prefix_ext_eq (mem_pT_prefix hg) (mem_pT_prefix hg'))

section Entropy

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- `m(S) log(1/m(S))` -/
noncomputable def ent (S : Set α) : ℝ := (μ S).toReal * Real.log (1 / (μ S).toReal)

theorem entropy_mul (C : Set α) (hC : MeasurableSet C) (b : ℕ) (f : α → Fin (2 ^ b))
    (hf : ∀ z, MeasurableSet (f ⁻¹' {z})) :
    ∑ z, ent μ (C ∩ f ⁻¹' {z}) ≤ ent μ C + (μ C).toReal * b * Real.log 2 := by
  by_cases h0 : μ C = 0
  · have : ∀ z, μ (C ∩ f ⁻¹' {z}) = 0 := fun z => measure_mono_null Set.inter_subset_left h0
    simp [ent, this, h0]
  · have hpos : 0 < μ C := pos_iff_ne_zero.mpr h0
    have hm : 0 < (μ C).toReal := ENNReal.toReal_pos h0 (measure_ne_top μ C)
    have h2 := (QStateSearch.entropy_step μ C hC hpos b f hf).2
    have h3 := mul_le_mul_of_nonneg_left h2 hm.le
    rw [Finset.mul_sum] at h3
    unfold ent
    calc ∑ z, (μ (C ∩ f ⁻¹' {z})).toReal * Real.log (1 / (μ (C ∩ f ⁻¹' {z})).toReal)
        = ∑ z, (μ C).toReal * ((μ (C ∩ f ⁻¹' {z})).toReal / (μ C).toReal *
            Real.log (1 / (μ (C ∩ f ⁻¹' {z})).toReal)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          field_simp
      _ ≤ _ := h3
      _ = _ := by ring

theorem sum_measure_part (C : Set α) (hC : MeasurableSet C) (b : ℕ) (f : α → Fin (2 ^ b))
    (hf : ∀ z, MeasurableSet (f ⁻¹' {z})) :
    ∑ z, (μ (C ∩ f ⁻¹' {z})).toReal = (μ C).toReal := by
  rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top μ _)]
  congr 1
  have := MeasureTheory.sum_measure_preimage_singleton (μ := μ.restrict C) (Finset.univ) (f := f)
    (fun z _ => hf z)
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Measure.restrict_apply (hf z), Set.inter_comm]

theorem eq2_gen (P : α → Prover)
    (hP : ∀ (h : List ℕ) (b : ℕ) (z : Fin (2 ^ b)), MeasurableSet {ψ | P ψ h b = z}) :
    ∀ (l : List (Step D W)), KrausOK l → ∀ (t : ℕ) (φ : Reg D W → ℂ) (h : List ℕ) (C : Set α),
    MeasurableSet C →
    ∑ g ∈ prefixTranscripts l t h, nsq (prefixBranch l t φ h g) *
      ent μ (C ∩ {ψ | consistent (P ψ) l h (g.drop h.length) = true})
    ≤ nsq φ * (ent μ C + (μ C).toReal * bitsBefore l t * Real.log 2)
  | [], _, t, φ, h, C, hC => by
      simp [prefixTranscripts, prefixBranch, bitsBefore, consistent]
  | .query :: rest, _, 0, φ, h, C, hC => by
      simp [prefixTranscripts, prefixBranch, bitsBefore, consistent]
  | .query :: rest, hK, t + 1, φ, h, C, hC => by
      have ih := eq2_gen P hP rest hK.tail t (ctrlQuery 1 *ᵥ φ) h C hC
      simp only [prefixTranscripts, prefixBranch, bitsBefore]
      rw [ctrlQuery_one, one_mulVec] at ih ⊢
      simpa only [consistent_query] using ih
  | .unitary U :: rest, hK, t, φ, h, C, hC => by
      have ih := eq2_gen P hP rest hK.tail t ((U : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) h C hC
      simp only [prefixTranscripts, prefixBranch, bitsBefore]
      rw [nsq_unitary] at ih
      simpa only [consistent_unitary] using ih
  | .vmsg m K :: rest, hK, t, φ, h, C, hC => by
      have hKm : ∑ a, (K a)ᴴ * K a = 1 := hK m K (List.mem_cons_self ..)
      simp only [prefixTranscripts, bitsBefore]
      rw [Finset.sum_biUnion (pairwise_part rest t m h)]
      calc _ = ∑ a : Fin m, ∑ g ∈ prefixTranscripts rest t (h ++ [a.val]),
              nsq (prefixBranch rest t (K a *ᵥ φ) (h ++ [a.val]) g) *
                ent μ (C ∩ {ψ | consistent (P ψ) rest (h ++ [a.val])
                  (g.drop (h ++ [a.val]).length) = true}) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => ?_
            simp only [prefixBranch]
            rw [sum_part (fun a => K a *ᵥ φ) a hg, drop_of_prefix_ext (mem_pT_prefix hg)]
            simp only [consistent]
        _ ≤ ∑ a : Fin m, nsq (K a *ᵥ φ) *
              (ent μ C + (μ C).toReal * bitsBefore rest t * Real.log 2) :=
            Finset.sum_le_sum fun a _ => eq2_gen P hP rest hK.tail t _ _ C hC
        _ = _ := by rw [← Finset.sum_mul, nsq_kraus K hKm]
  | .pmsg b U :: rest, hK, t, φ, h, C, hC => by
      set f : α → Fin (2 ^ b) := fun ψ => P ψ h b with hfdef
      have hf : ∀ z, MeasurableSet (f ⁻¹' {z}) := fun z => hP h b z
      simp only [prefixTranscripts, bitsBefore]
      rw [Finset.sum_biUnion (pairwise_part rest t (2 ^ b) h)]
      calc _ = ∑ z : Fin (2 ^ b), ∑ g ∈ prefixTranscripts rest t (h ++ [z.val]),
              nsq (prefixBranch rest t ((U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) (h ++ [z.val]) g) *
                ent μ ((C ∩ f ⁻¹' {z}) ∩ {ψ | consistent (P ψ) rest (h ++ [z.val])
                  (g.drop (h ++ [z.val]).length) = true}) := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun g hg => ?_
            simp only [prefixBranch]
            rw [sum_part (fun z => (U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ) z hg,
              drop_of_prefix_ext (mem_pT_prefix hg)]
            congr 2
            ext ψ
            simp only [consistent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
              Set.mem_singleton_iff, Bool.and_eq_true, decide_eq_true_eq, hfdef, Fin.val_inj]
            tauto
        _ ≤ ∑ z : Fin (2 ^ b), nsq φ *
              (ent μ (C ∩ f ⁻¹' {z}) + (μ (C ∩ f ⁻¹' {z})).toReal * bitsBefore rest t * Real.log 2) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have := eq2_gen P hP rest hK.tail t ((U z : Matrix (Reg D W) (Reg D W) ℂ) *ᵥ φ)
              (h ++ [z.val]) (C ∩ f ⁻¹' {z}) (hC.inter (hf z))
            rwa [nsq_unitary] at this
        _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              sum_measure_part μ C hC b f hf]
            have he := entropy_mul μ C hC b f hf
            have hn := nsq_nonneg φ
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left he hn]

end Entropy

end QStateSearch.QS4E

namespace QStateSearch.QS4E

theorem uniformSphere_univ (D : ℕ) :
    uniformSphere D Set.univ = 0 ∨ uniformSphere D Set.univ = 1 := by
  unfold uniformSphere
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, smul_eq_mul]
  set c := (volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere Set.univ with hc
  by_cases h0 : c = 0
  · left; simp [h0]
  · right
    have htop : c ≠ ⊤ := by
      rw [hc, Measure.toSphere_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
    exact ENNReal.inv_mul_cancel h0 htop

instance (D : ℕ) : IsFiniteMeasure (uniformSphere D) :=
  ⟨by rcases uniformSphere_univ D with h | h <;> simp [h]⟩

theorem ent_univ (D : ℕ) : ent (uniformSphere D) Set.univ = 0 := by
  unfold ent
  rcases uniformSphere_univ D with h | h <;> simp [h]

end QStateSearch.QS4E

open QStateSearch QStateSearch.QS4E in
theorem solution {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (V : Verifier D W) (t : ℕ)
    (ht : t < numQueries V) (P : EuclideanSpace ℂ (Fin D) → Prover)
    (hP : IsMeasurableProverFamily P) :
    ∑ h ∈ prefixTranscripts V.steps t [],
        (∑ x, ‖prefixBranch V.steps t V.init [] h x‖ ^ 2) *
          ((uniformSphere D {ψ | consistent (P ψ) V.steps [] h}).toReal *
            Real.log (1 / (uniformSphere D {ψ | consistent (P ψ) V.steps [] h}).toReal))
      ≤ bitsBefore V.steps t * Real.log 2 := by
  have key := eq2_gen (uniformSphere D) P hP V.steps V.kraus_complete t V.init [] Set.univ
    MeasurableSet.univ
  have hn : nsq V.init = 1 := V.init_norm
  simp only [List.length_nil, List.drop_zero, Set.univ_inter, ent_univ, hn, one_mul,
    zero_add] at key
  unfold nsq ent at key
  refine key.trans ?_
  have hb : (0 : ℝ) ≤ bitsBefore V.steps t * Real.log 2 := by positivity
  rcases uniformSphere_univ D with h | h <;> simp [h, hb]
