-- Prove2me | solution 1 for GlobalTheory.Spread.exists_fg_forall_over_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:43:50.475487+00:00
-- url     : https://prove2.me/submissions/5706c379-cc22-446f-a182-c6685bbb9b35

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Theorems.hex_ac.hex_57.Thm_GlobalTheory_Spread_lbIso_pull_comp
import Theorems.hex_e5.hex_f1.Thm_GlobalTheory_Spread_exists_fg_over_lbIso
import Theorems.hex_4f.hex_c9.Thm_GlobalTheory_Spread_fg_iSup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.Spread
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {B Z S : Scheme.{0}} (pB : B ⟶ Sp k) [QuasiCompact pB]
  [QuasiSeparated pB] (q : Z ⟶ S) [LocallyOfFinitePresentation q]
namespace GlobalTheory.Spread
theorem _root_.solution {R₁ : Subalgebra k A} (h₁ : R₁.FG) (y : Sp R₁ ⟶ S) {J : Type} [Finite J]
    (Φ : J → (pullback pB (spMap (algebraMap k A)) ⟶ Z))
    (hΦ : ∀ i, Φ i ≫ q = pullback.snd _ _ ≫ spMap R₁.val.toRingHom ≫ y)
    {L : J → LB Z} {M : J → LB B} (hL : ∀ i, (L i).IsLB) (hM : ∀ i, (M i).IsLB)
    (H : ∀ i, LBIso ((L i).pull (Φ i)) ((M i).pull (pullback.fst _ _))) :
    ∃ (R : Subalgebra k A) (h : R₁ ≤ R), R.FG ∧ ∀ i, ∃ ψ : pullback pB (spMap (algebraMap k R)) ⟶ Z,
      ψ ≫ q = pullback.snd _ _ ≫ spMap (Subalgebra.inclusion h).toRingHom ≫ y ∧ bcMap pB R.val ≫ ψ = Φ i ∧
      LBIso ((L i).pull ψ) ((M i).pull (pullback.fst _ _)) := by
  choose R h ψ hR e₁ e₂ e₃ using fun i => exists_fg_over_lbIso pB q h₁ y (Φ i) (hΦ i) (hL i) (hM i) (H i)
  have hle (i) : R i ≤ R₁ ⊔ ⨆ i, R i := le_sup_of_le_right (le_iSup R i)
  refine ⟨R₁ ⊔ ⨆ i, R i, le_sup_left, h₁.sup (fg_iSup hR), fun i =>
    ⟨bcMap pB (Subalgebra.inclusion (hle i)) ≫ ψ i, ?_, ?_,
      lbIso_pull_comp _ rfl (bcMap_fst pB _).symm (e₃ i)⟩⟩
  · rw [Category.assoc, e₁, bcMap_snd_assoc, ← Category.assoc (spMap _), spMap_comp_ring]
    rfl
  · rw [bcMap_comp_of_eq_assoc pB _ _ (R i).val fun _ => rfl, e₂]
end GlobalTheory.Spread
