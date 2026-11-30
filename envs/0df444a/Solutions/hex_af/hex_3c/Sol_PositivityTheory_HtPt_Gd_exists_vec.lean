-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:49:09.896821+00:00
-- url     : https://prove2.me/submissions/ce9febab-2484-4eb9-8d4b-64df12ccd1ea

import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
namespace PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [IsAlgClosed C] [CharZero C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
omit [IsAlgClosed C] [CharZero C] in
private theorem htPoint_e_antisymm (P : HTPoint C O c κ N V Ω) (x y : V) : P.e x y = - P.e y x := by
  have h := P.alt (x + y)
  simp only [map_add, LinearMap.add_apply, P.alt, zero_add, add_zero] at h
  linear_combination h
omit [IsAlgClosed C] [CharZero C] in
private theorem htPoint_eq_zero_of_e_left_eq_zero (P : HTPoint C O c κ N V Ω) {x : V} (h : ∀ y, P.e x y = 0) : x = 0 :=
  P.nondeg x (fun z => by rw [htPoint_e_antisymm P z x, h z, neg_zero])
omit [IsAlgClosed C] [CharZero C] in
private theorem htPoint_exists_basis_rho_t_span (P : HTPoint C O c κ N V Ω) :
    ∃ B : Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) C V,
      (∀ q, B q = P.ρ (RingOfIntegers.basis E q.2) (P.t q.1)) ∧
      P.T = Submodule.span O (Set.range fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
        P.ρ (RingOfIntegers.basis E q.2) (P.t q.1)) := by
  have hfree : IsFreeOn P.ρ P.T P.t := P.free
  obtain ⟨hli, hspan, hT⟩ := hfree
  have hsp : ⊤ ≤ Submodule.span C (Set.range fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      P.ρ (RingOfIntegers.basis E q.2) (P.t q.1)) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro y hy
    rw [hT] at hy
    exact Submodule.span_subset_span O C _ hy
  exact ⟨Basis.mk hli hsp, fun q => Basis.mk_apply hli hsp q, hT⟩
omit [IsAlgClosed C] [CharZero C] in
private theorem htPoint_exists_linearMap_ext_of_T (P : HTPoint C O c κ N V Ω) (g : P.T →ₗ[O] O) :
    ∃ ℓ : V →ₗ[C] C, ∀ y (hy : y ∈ P.T), ℓ y = algebraMap O C (g ⟨y, hy⟩) := by
  obtain ⟨B, hB, hT⟩ := htPoint_exists_basis_rho_t_span P
  have hbT : ∀ q, B q ∈ P.T := by
    intro q
    rw [hB, hT]
    exact Submodule.subset_span ⟨q, rfl⟩
  refine ⟨B.constr C (fun q => algebraMap O C (g ⟨B q, hbT q⟩)), ?_⟩
  intro y hy
  have hy' : y ∈ Submodule.span O (Set.range fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      P.ρ (RingOfIntegers.basis E q.2) (P.t q.1)) := hT ▸ hy
  revert hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    intro hy
    have e2 : (⟨_, hy⟩ : P.T) = ⟨B q, hbT q⟩ := Subtype.ext (hB q).symm
    rw [e2]
    have h1 := B.constr_basis C (fun q => algebraMap O C (g ⟨B q, hbT q⟩)) q
    exact (congrArg (B.constr C (fun q => algebraMap O C (g ⟨B q, hbT q⟩))) (hB q)).symm.trans h1
  | zero =>
    intro hy
    have : (⟨0, hy⟩ : P.T) = 0 := rfl
    rw [map_zero, this, map_zero, map_zero]
  | add x z hx hz ihx ihz =>
    intro hy
    have hxT : x ∈ P.T := hT ▸ hx
    have hzT : z ∈ P.T := hT ▸ hz
    have : (⟨x + z, hy⟩ : P.T) = ⟨x, hxT⟩ + ⟨z, hzT⟩ := rfl
    rw [map_add, this, map_add, map_add, ihx hxT, ihz hzT]
  | smul a x hx ihx =>
    intro hy
    have hxT : x ∈ P.T := hT ▸ hx
    have : (⟨a • x, hy⟩ : P.T) = a • ⟨x, hxT⟩ := rfl
    rw [this, ← algebraMap_smul C a x, LinearMap.map_smul, LinearMap.map_smul, ihx hxT,
      smul_eq_mul, smul_eq_mul, map_mul]
omit [IsAlgClosed C] [CharZero C] in
private theorem htPoint_exists_e_left_eq_linearMap (P : HTPoint C O c κ N V Ω) (ℓ : V →ₗ[C] C) :
    ∃ w : V, ∀ y, P.e w y = ℓ y := by
  obtain ⟨B, -, -⟩ := htPoint_exists_basis_rho_t_span P
  haveI : FiniteDimensional C V := Module.Finite.of_basis B
  have hinj : Function.Injective P.e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact htPoint_eq_zero_of_e_left_eq_zero P (fun y => by rw [hx, LinearMap.zero_apply])
  have hsurj : Function.Surjective P.e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨w, hw⟩ := hsurj ℓ
  exact ⟨w, fun y => by rw [hw]⟩
end PositivityTheory.HtPt.Gd
end
end

set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [IsAlgClosed C] [CharZero C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
omit [IsAlgClosed C] [CharZero C]
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution (P : HTPoint C O c κ N V Ω) (g : P.T →ₗ[O] O) :
    ∃ w : V, ∀ y : P.T, P.e w y = algebraMap O C (g y) := by
  obtain ⟨ℓ, hℓ⟩ := htPoint_exists_linearMap_ext_of_T P g
  obtain ⟨w, hw⟩ := htPoint_exists_e_left_eq_linearMap P ℓ
  exact ⟨w, fun y => by rw [hw]; exact hℓ y y.2⟩
end PositivityTheory.HtPt.Gd
