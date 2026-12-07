-- Prove2me | solution 1 for GlobalTheory.TrueGeo.HtIndep.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:01:58.766436+00:00
-- url     : https://prove2.me/submissions/89d9d7b6-7762-4520-a659-d95edf40a655

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_cf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePlacesLgNeZero
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
import Theorems.hex_02.hex_08.Thm_GlobalTheory_TrueGeo_HtIndep_below_spMap_comp
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_TrueGeo_HtIndep_lg_act
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_TrueGeo_finite_places_lg_ne_zero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtIndep
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {C : CxSt F} {A : Adl C Y} {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.TrueGeo.HtIndep
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y), A.IsModel → ∀ x : Y.X, IsClosed ({x} : Set Y.X) → (∀ (v : HeightOneSpectrum (𝓞 F)) (e e' : Ext v), ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v e y = ∑ᶠ (y : AlgPt Y) (_ : below y.1 = x), A.lg v e' y) ∧ {v : HeightOneSpectrum (𝓞 F) | ∃ (e : Ext v) (y : AlgPt Y), below y.1 = x ∧ A.lg v e y ≠ 0}.Finite := by
  intro F _ _ C Y A hA x hx
  obtain ⟨M, L, k, cf, hI⟩ := hA
  refine ⟨fun v e e' => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := ExtConj.conj v e e'
    refine (finsum_comp_equiv (actEquiv g)
      (f := fun y : AlgPt Y => ∑ᶠ (_ : below y.1 = x), A.lg v e y)).symm.trans (finsum_congr fun y => ?_)
    have hb : below (act g y).1 = below y.1 := below_spMap_comp _ _
    change ∑ᶠ (_ : below (act g y).1 = x), A.lg v e (act g y) = _
    rw [hb, lg_act hI e e' g hg y]
  · have hP : {y : AlgPt Y | below y.1 = x}.Finite :=
      Set.finite_coe_iff.1 (ExtConj.pts Y x hx).2
    refine (hP.biUnion fun y _ => finite_places_lg_ne_zero F C Y A M L k cf hI y).subset ?_
    rintro v ⟨e, y, hy, h⟩
    exact Set.mem_iUnion₂.2 ⟨y, hy, e, h⟩
end GlobalTheory.TrueGeo.HtIndep
