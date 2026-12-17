-- Prove2me | solution 1 for GlobalTheory.ConstLat.not_unitAt_of_atTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:06.184082+00:00
-- url     : https://prove2.me/submissions/b74a8ed4-7713-45e1-b303-54bcb0139d47

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplDetNeZeroOfIsotropic
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_09.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegular
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_93.hex_d3.Thm_GlobalTheory_HalfGlue_lt_one_iff
import Theorems.hex_07.hex_96.Thm_GlobalTheory_HalfGlue_val_stalk
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e4.hex_44.Thm_GlobalTheory_Mean4O_Cover_ThroughFibre_exists_algPt_through
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_12.hex_99.Thm_GlobalTheory_ZH_PowSec_Reg_mem_O
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat
namespace GlobalTheory.ConstLat
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {p : ℕ} (hp : p.Prime) (V : Cover Y)
    (W : Y.X.Opens) (hW : genericPoint Y.X ∈ W) (U : V.X.Opens) (f : V.X.functionField)
    (h : AtTest V W p fun _ e _ z yt => ⊤ ≤ yt ⁻¹ᵁ U → e.w (valAt (z ≫ V.j) f) < 1)
    (x : V.X) (hx : x ∈ U) (hpx : ¬ IsUnit (p : V.X.presheaf.stalk x)) : ¬ UnitAt x f := by
  intro hu
  obtain ⟨W', hxW', hW'⟩ := hu.exists_nhds
  obtain ⟨v, e, y, z, yt, hv, hy, hz, hyt, hle, -⟩ :=
    GlobalTheory.Mean4O.Cover.ThroughFibre.exists_algPt_through F Y V p hp W hW (U ⊓ W') x ⟨hx, hxW'⟩ hpx
  have h1 := h v hv e y hy z yt hz hyt fun q hq => (hle hq).1
  obtain ⟨a, ha, hf⟩ := hW' (yt (IsLocalRing.closedPoint e.O)) (hle trivial).2
  rw [← hyt, ← hf, GlobalTheory.HalfGlue.val_stalk, GlobalTheory.HalfGlue.lt_one_iff e.w e.O e.mem_O] at h1
  exact IsLocalRing.residue_ne_zero_iff_isUnit _ |>.2 (ha.map _) h1
end GlobalTheory.ConstLat
