-- Prove2me | solution 1 for GlobalTheory.ValSpec.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:46:21.101689+00:00
-- url     : https://prove2.me/submissions/9950cd50-e972-416c-9f53-6695cd04921b

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLocalRingPoints
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTrdegValuationBound
import Theorems.hex_a8.hex_cc.Thm_P2M_GlobalTheory_ValSpec_universallyClosed___3efa86191a7e
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ValSpec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.ValSpec
theorem _root_.solution (Z : Mdl Y i₀) {Ω : Type} [Field Ω] (R : ValuationSubring Ω) (w : Sp Ω ⟶ Z.X)
    (y : Sp R ⟶ (Y Z.i).X) (h : w ≫ Z.π = spMap R.subtype ≫ y) :
    ∃ V : Sp R ⟶ Z.X, spMap R.subtype ≫ V = w ∧ V ≫ Z.π = y := by
  have := universallyClosed_π Z
  have hv : (ValuativeCriterion.Existence ⊓ @QuasiCompact) Z.π := by
    rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
  obtain ⟨⟨l, h₁, h₂⟩⟩ := hv.1 ⟨R, Ω, w, y, ⟨h⟩⟩
  exact ⟨l, h₁, h₂⟩
end GlobalTheory.ValSpec
