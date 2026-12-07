-- Prove2me | solution 1 for GlobalTheory.FinZeta.MoveVac.actO_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:28:31.64789+00:00
-- url     : https://prove2.me/submissions/9104cc9b-7390-440c-acc9-5beccdff0ea1

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Definitions.hex_8b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmAdeleIdempotentOfPlaceProperties
import Definitions.hex_7c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorFixesLatticeVacuumNonsplitUnramified
import Definitions.hex_d6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorKeepsLatticeVacuumOfTrivialAt
import Theorems.hex_84.hex_1a.Thm_P2M_GlobalTheory_FinZeta_MoveVac_mt_one__93a6c98bcd87
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_f3.hex_fc.Thm_GlobalTheory_InertVac_placeIdem_smul_eq
import Theorems.hex_7a.hex_ed.Thm_GlobalTheory_PlaceComponent_mt_gAt
import Theorems.hex_5a.hex_44.Thm_GlobalTheory_PlaceTensor_idem_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.MoveVac
namespace GlobalTheory.FinZeta.MoveVac
theorem _root_.solution {D : D7} {S T : HSp D} {v : HeightOneSpectrum (𝓞 D.host.F)} {g : GA D T}
    (hg : projV T v g = 1) {u : WO S T} (hu : u ∈ latO S T (frameLat S) (frameLat T) fun w => w = v) :
    actO S T 1 g u = u := by
  have hid : IsPlaceIdem D v (pairA D.host.F 0 (singleV D.host.F v 1)) :=
    ((GlobalTheory.PlaceTensor.idem_spec D).2.2.2.1 v).2.2
  have hgA : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.gAt T (.inl v) g = 1 := by
    show GlobalTheory.AdelicU.emb D.sp.cm.sig T.gram v (GlobalTheory.AdelicU.proj D.sp.cm.sig T.gram v g) = 1
    rw [show GlobalTheory.AdelicU.proj D.sp.cm.sig T.gram v g = 1 from hg, map_one]
  have hm : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.idem D (.inl v) • Formalism.L2.Theta.mt T g =
      GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.idem D (.inl v) • (1 : Matrix (Fin T.rank) (Fin T.rank) (AE D)) := by
    have h := GlobalTheory.PlaceComponent.mt_gAt T (.inl v) g
    rw [hgA, mt_one'] at h
    rw [eq_sub_of_add_eq h.symm, sub_smul, one_smul, sub_sub_cancel]
  have hu' : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.idem D (.inl v) • u = u := GlobalTheory.InertVac.placeIdem_smul_eq hid hu
  unfold actO
  rw [inv_one, mt_one', Matrix.mul_one, ← hu', Matrix.mul_smul, ← Matrix.smul_mul, hm,
    Matrix.smul_mul, Matrix.one_mul]
end GlobalTheory.FinZeta.MoveVac
