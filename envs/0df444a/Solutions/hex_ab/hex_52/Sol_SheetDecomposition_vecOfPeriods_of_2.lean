-- Prove2me | solution 2 for SheetDecomposition.vecOfPeriods_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:22:38.619869+00:00
-- url     : https://prove2.me/submissions/dbb2b3b3-aaeb-4675-bde7-92267d9ada87

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Theorems.hex_a5.hex_ad.Thm_SheetDecomposition_goodExp_univ
import Theorems.hex_32.hex_d5.Thm_SheetDecomposition_vecSlice
import Theorems.hex_1d.hex_27.Thm_SheetDecomposition_liftFam
import Theorems.hex_02.hex_0f.Thm_SheetDecomposition_vecAt_of_goodExp
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_HolPeriods_isHolTo_comp
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_ae.hex_24.Thm_SheetDecomposition_GoodExp_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv
namespace SheetDecomposition
theorem _root_.solution : HolCoord → VecOfPeriods := by
  intro HC E _ _ _ H D l Xo c Y S Ω _ K _ J _ y 𝔐 κ σ g ty FU i n V z xF R P h hV hz hxF hP hh hall t₀ ht₀
  have hE₀ := (FU.hol i n V P hV hP).2
  have G₀ : ∀ t ∈ V, GoodExp Xo.univ.t (FU.u i (P t)) (R t) (fun x => h t *ᵥ x) fun ζ => (FU.ex i (P t) ζ).left :=
    fun t ht => goodExp_univ FU i (R t) (P t) (h t) (hP.1 t ht) (hall t ht).1 (hall t ht).2.1 (hall t ht).2.2.1
      (vecSlice (e := fun t ζ => (FU.ex i (P t) ζ).left) hE₀ ht)
  obtain ⟨e₁, hE₁, G₁⟩ := liftFam Y.m0.toSABMap hV ht₀ (z₀ := fun t => FU.u i (P t)) hxF
    (fun t ht => (hall t ht).2.2.2.2.1) (e := fun t ζ => (FU.ex i (P t) ζ).left) hE₀ G₀
  obtain ⟨e₂, hE₂, G₂⟩ := liftFam 𝔐.m hV ht₀ (z₀ := fun t => z t ≫ 𝔐.f) hz (fun _ _ => rfl)
    (e := fun t ζ => e₁ t ζ ≫ Y.m.φ) (GlobalTheory.HolTorsion.isHolTo_comp hE₁ Y.m.φ)
    (fun t ht => (G₁ t ht).push Y.m (hall t ht).2.2.2.1)
  exact vecAt_of_goodExp HC 𝔐 hV hz hh (fun t ht => (hall t ht).2.1) hE₂ G₂ ht₀
end SheetDecomposition
