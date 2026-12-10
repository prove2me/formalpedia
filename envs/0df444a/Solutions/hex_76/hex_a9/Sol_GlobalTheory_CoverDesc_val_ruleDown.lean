-- Prove2me | solution 1 for GlobalTheory.CoverDesc.val_ruleDown
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:18:35.485811+00:00
-- url     : https://prove2.me/submissions/3bd7e496-7f07-4513-8050-592af4b44246

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_c9.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_EvNatPf
import Definitions.hex_e2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricPointOfFaithfullyFlatFiniteTyStatement
import Definitions.hex_21.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatDescentGeometricPointsStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftFiniteEtaleSurjectionTestRingStatement
import Definitions.hex_9a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleGoodCoverLevelMapStatement
import Definitions.hex_3f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionConstantOnFibresDescends
import Theorems.hex_da.hex_17.Thm_GlobalTheory_CoverDesc_val_exists
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.CoverDesc
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (d : DeltaDat Xo c 0) (hpq : 1 ≤ Dw.p + Dw.q) (hl : d.IsLev)
include hpq hl
namespace GlobalTheory.CoverDesc
theorem _root_.solution {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {g : Rul d.Xo₂ d.c₂} (hg : g ∈ sec d.Xo₂ d.c₂ a n)
    (hF : GlobalTheory.LevPull.FibConst d g) (p : TRing c.F) (y : FrPt Xo c p.R) : Val d g p y (ruleDown d g p y) := by
  have h := val_exists d hpq hl hg hF p y
  have e : ruleDown d g p y = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec
end GlobalTheory.CoverDesc
