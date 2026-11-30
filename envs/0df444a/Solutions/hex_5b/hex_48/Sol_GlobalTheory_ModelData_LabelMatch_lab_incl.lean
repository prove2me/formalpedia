-- Prove2me | solution 1 for GlobalTheory.ModelData.LabelMatch.lab_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:15.261363+00:00
-- url     : https://prove2.me/submissions/863166f9-4098-4805-ac0f-50bcb8050c8d

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsio
import Theorems.hex_c8.hex_28.Thm_GlobalTheory_ModelData_LabelMatch_qEq_incl
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_ModelData_LabelMatch_lab_pow
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.LabelMatch
variable {O : Type} [CommRing O] {N : NumD O}
variable {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La} {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.LabelMatch
theorem _root_.solution (H : Labels N EF ζ lab) {k k' : ℕ} (hk : 0 < k) (hk' : k' ≠ 0) (x : La) (p : N.QT k)
    (q : N.QT (k * k')) (a : q.1.1 = p.1.1 ^ k') (b : q.1.2 = p.1.2) :
    N.QEq (lab k x) p ↔ N.QEq (lab (k * k') (k' • x)) q := by
  have hk0 : 0 < k' := Nat.pos_of_ne_zero hk'
  have E := N.qEq_equivalence k
  have E' := N.qEq_equivalence (k * k')
  let p₀ : N.QT k := ⟨((lab (k * k') x).1.1, (lab (k * k') x).1.2 ^ k'), by
    have h : (lab (k * k') x).1.2 ^ (k * k') = _ := N.mem_QT.1 (lab (k * k') x).2
    rw [NumD.mem_QT, ← pow_mul, ← h, mul_comm k' k]⟩
  have h0 : N.QEq p₀ (lab k x) := H.2.2.2.1 k k' hk hk0 x p₀ rfl rfl
  have h1 : N.QEq (lab (k * k') x ^ k') (lab (k * k') (k' • x)) := by
    have := lab_pow H (Nat.mul_pos hk hk0) x (k' - 1)
    rwa [Nat.sub_add_cancel hk0] at this
  have h2 := qEq_incl p₀ p (lab (k * k') x ^ k') q hk' rfl rfl a b
  exact ⟨fun h => E'.trans (E'.symm h1) (h2.1 (E.trans h0 h)), fun h => E.trans (E.symm h0) (h2.2 (E'.trans h1 h))⟩
end GlobalTheory.ModelData.LabelMatch
