-- Prove2me | solution 1 for PositivityTheory.HtPt.Ge.Tan.unit_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:19:58.518703+00:00
-- url     : https://prove2.me/submissions/f95f097b-709e-4673-9cae-ba853b81c86e

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_c1.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EmbeddingBaseChangeCompatStatement
import Definitions.hex_8b.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeEmbSub
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_73.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePartStatement
import Definitions.hex_3e.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFiniteStatement
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_75.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLocalExtensionExistsStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_cc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversalStatement
import Definitions.hex_d8.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomAddMulOfUnitSectionStatement
import Definitions.hex_66.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEvalStatement
import Definitions.hex_28.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeCanon
import Theorems.hex_65.hex_dd.Thm_PositivityTheory_HtPt_Ge_Tan_one_left_eq
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge PositivityTheory.HtPt.Ge.Tan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieEx
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
  {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}
  {j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤))}
  {V V' : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
  [AddCommGroup V'] [Module R V'] [Module Rᵐᵒᵖ V'] [IsCentralScalar R V']
namespace PositivityTheory.HtPt.Ge.Tan
theorem _root_.solution (hj : Γ.IsEmb (Γ.btOrder ⊤) j) :
    η[Γ.G].left ≫ j = Spec.map (CommRingCat.ofHom (ev1 Γ).toRingHom) := by
  have h1 : (Γ.pt 1).left = (genPt R).hom ≫ η[Γ.G].left := by
    rw [map_one, one_left_eq]
  have h2 := hj.pt 1
  rw [h1, Category.assoc] at h2
  let ρ := Spec.preimage (η[Γ.G].left ≫ j)
  have hρ : Spec.map ρ = η[Γ.G].left ≫ j := Spec.map_preimage _
  rw [← hρ]
  rw [← hρ] at h2
  change Spec.map _ ≫ Spec.map ρ = _ at h2
  rw [← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  have h4 := congrArg (fun g => g.hom f) h3
  exact IsFractionRing.injective R (FractionRing R) h4
end PositivityTheory.HtPt.Ge.Tan
