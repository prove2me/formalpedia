-- Prove2me | solution 1 for GlobalTheory.GalCentral.redFn_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:55.333357+00:00
-- url     : https://prove2.me/submissions/12965139-f145-41c2-8e50-ef665c3196b7

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoprimeScalarCentralElement
import Theorems.hex_64.hex_7e.Thm_GlobalTheory_GalCentral_eq_int_of_submatrix
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalCentral
variable {D : D7}
namespace GlobalTheory.GalCentral
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank} (hr : V.rank = L.r)
    {g : G0 L.Pg L.r} {k : GA D V} (hk : Lev.IsLevelLift V β L g k) (m : ℤ)
    (hg : ∀ P, (g P).1 = m • (1 : Matrix (Fin L.r) (Fin L.r) (kP P.1))) :
    ∀ P ∈ L.Pg, (redFn β P (Lev.finE V k)).1 = m • (1 : Matrix (Fin V.rank) (Fin V.rank) (kP P)) := by
  intro P hP
  have e : upperLeftBlock L.hr (redFn β P (Lev.finE V k)) = g ⟨P, hP⟩ := congrFun hk.2.2 ⟨P, hP⟩
  have e' := (congrArg Units.val e).trans (hg ⟨P, hP⟩)
  rw [upper_block_val_submatrix _ (blockTri_blkOf_le _ _ (parLev_g hk.2.1 hP))] at e'
  exact eq_int_of_submatrix hr L.hr e'
end GlobalTheory.GalCentral
