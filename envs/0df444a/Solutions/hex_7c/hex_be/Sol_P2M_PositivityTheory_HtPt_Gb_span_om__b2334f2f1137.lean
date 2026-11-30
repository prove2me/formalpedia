-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:07.60125+00:00
-- url     : https://prove2.me/submissions/b4ecade0-f87e-4612-b4d7-3692abedef28

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
import Theorems.hex_e2.hex_13.Thm_P2M_PositivityTheory_HtPt_Gb_pow_smul_mem_om__27b59e0d6a44
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  {D : HTChart A K c p R N Ω}
  {C O : Type} [Field C] [CommRing O] [Algebra O C] {κ' : O}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
  {φ : A →+* O} {P : HTPoint C O c κ' N V Ω'} {ι : D.om →ₛₗ[φ] Ω'}
namespace PositivityTheory.HtPt.Gb
theorem _root_.solution (hred : D.ReducesTo φ P ι) (hκ : κ' ∣ (p : O) ^ R) :
    Submodule.span O (ι '' {x : D.om | (x : Ω) ∈ D.om'}) = P.om' := by
  have hn : ∀ y : Ω', (p ^ R) • y = (p : O) ^ R • y := fun y => by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hι : ∀ x : D.om, ι ((p : A) ^ R • x) = (p : O) ^ R • ι x := fun x => by
    rw [ι.map_smulₛₗ, map_pow, map_natCast]
  have a1 : ∀ y ∈ P.om, (p : O) ^ R • y ∈ P.om' := by
    intro y hy
    obtain ⟨w, hw⟩ := hκ
    obtain ⟨x, hx, e⟩ := P.κ_mem _ (P.om.smul_mem w hy)
    exact ⟨x, hx, by rw [hw, mul_smul]; exact e⟩
  have a2 : ∀ y ∈ P.om, (p : O) ^ R • y ∈
      Submodule.span O (ι '' {x : D.om | (x : Ω) ∈ D.om'}) := by
    intro y hy
    rw [← hred.span_eq] at hy
    have : Submodule.span O (Set.range ι) ≤ (Submodule.span O
        (ι '' {x : D.om | (x : Ω) ∈ D.om'})).comap ((p : O) ^ R • LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨(p : A) ^ R • x, pow_smul_mem_om' D x.2, hι x⟩
    exact this hy
  have ht : ∀ x, P.tate x ∈ P.T := by
    intro x
    refine P.T.sum_mem fun i _ => ?_
    rw [← (RingOfIntegers.basis E).sum_repr (x i), map_sum, LinearMap.sum_apply]
    refine P.T.sum_mem fun k _ => ?_
    rw [map_zsmul, LinearMap.smul_apply]
    refine zsmul_mem ?_ _
    rw [P.free.2.2]
    exact Submodule.subset_span ⟨(i, k), rfl⟩
  apply le_antisymm
  · have h : D.om' ≤ (P.om'.comap ι).map D.om.subtype := by
      refine sup_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨⟨D.h x, D.h_mem x⟩, ?_, rfl⟩
        obtain ⟨y, hy, e⟩ := hred.ht_eq x
        change ι _ ∈ P.om'
        rw [e, hn]
        exact P.om'.add_mem ⟨_, ht x, rfl⟩ (a1 y hy)
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨(p : A) ^ R • ⟨x, hx⟩, ?_, rfl⟩
        change ι _ ∈ P.om'
        rw [hι]
        refine a1 _ ?_
        rw [← hred.span_eq]
        exact Submodule.subset_span ⟨_, rfl⟩
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := h hx
    rw [← (Subtype.ext e : x' = x)]
    exact hx'
  · rw [HTPoint.om', Submodule.map_le_iff_le_comap]
    conv_lhs => rw [P.free.2.2]
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    have e0 : P.ρ (RingOfIntegers.basis E k) (P.t i) =
        P.tate (Pi.single i (RingOfIntegers.basis E k)) := by
      rw [HTPoint.tate, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    obtain ⟨y, hy, e⟩ := hred.ht_eq (Pi.single i (RingOfIntegers.basis E k))
    change P.ht (P.ρ (RingOfIntegers.basis E k) (P.t i)) ∈ Submodule.span O _
    rw [e0, eq_sub_of_add_eq e.symm, hn]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, Submodule.mem_sup_left
      (Submodule.subset_span ⟨_, rfl⟩), rfl⟩) (a2 y hy)
end PositivityTheory.HtPt.Gb
