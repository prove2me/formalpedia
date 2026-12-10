-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.range_subset_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:17.34897+00:00
-- url     : https://prove2.me/submissions/76efa5fb-5fae-4d17-9f4e-7e6d9aab8670

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_27.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsVal
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.LocM GlobalTheory.Points
open GlobalTheory.GradedPieces IsLocalRing
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z : Mdl Y i₀} {e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ}
variable {F : Z.X.Modules} (T : GrTriv Z e F) {V : Z.X.Opens} {k : Type} [Field k]
namespace GlobalTheory.LocM.FJ
theorem _root_.solution {x : Sp k ⟶ Z.X} {u : Vecs Dw (Y Z.i).t k} (h : Z.FlagAt x u) : Set.range x ⊆ Z.opn := by
  obtain ⟨a, φ, rfl, -⟩ := h
  rintro _ ⟨z, rfl⟩
  rw [← Z.cover]
  exact Set.mem_iUnion.2 ⟨a, le_preimage_specMap_fromSpec (Z.U a).2 (CommRingCat.ofHom φ) (Set.mem_univ z)⟩
end GlobalTheory.LocM.FJ
