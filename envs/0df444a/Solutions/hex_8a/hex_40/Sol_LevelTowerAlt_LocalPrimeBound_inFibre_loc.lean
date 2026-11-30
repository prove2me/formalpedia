-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.inFibre_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:39.486144+00:00
-- url     : https://prove2.me/submissions/8b715ab2-4c67-4562-999c-82f71f8ac53c

import Mathlib
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Definitions.hex_f1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionFieldStatement
import Definitions.hex_05.hex_b3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_InFibreLoc
import Theorems.hex_a7.hex_4e.Thm_PositivityTheory_HtPt_Gh_unitAt_centre_iff
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y) {L : Type} [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ 𝔐.X)
omit [∀ k, Fintype (J k)]
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution (P : Ideal (𝓞 L)) [P.IsPrime] {p : ℕ} (hp : (p : 𝓞 L) ∈ P) :
    InFibre 𝔐.ξ p ⟨centre (spMap (algebraMap (𝓞 L) (Localization.AtPrime P)) ≫ z), 𝔐.all _⟩ := fun hu => by
  have h := (PositivityTheory.HtPt.Gh.unitAt_centre_iff 𝔐.tie.gen _ (𝔐.all _) p).1 hu
  rw [← map_natCast (algebraMap (𝓞 L) (Localization.AtPrime P))] at h
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).1 h hp
end LevelTowerAlt.LocalPrimeBound
