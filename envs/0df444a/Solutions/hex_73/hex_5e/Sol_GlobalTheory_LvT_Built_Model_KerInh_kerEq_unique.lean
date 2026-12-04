-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Model.KerInh.kerEq_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:03.805506+00:00
-- url     : https://prove2.me/submissions/01018c0e-87bc-4947-a285-125923f87a90

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_3b.Thm_Formalism_L2_Col_evV_injective
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
namespace GlobalTheory.LvT.Built.Model.KerInh
theorem _root_.solution {D : D7} {u : D.what₂.Word} {B : Dat D u} {i : ℕ} (k k' : B.Ker i) (h : Dat.KerEq k) (h' : Dat.KerEq k') : k = k' := by
  funext b b' d d'
  have e : k b b' ((B.I.S i).rep ((B.I.S i).cl b d)) ((B.I.S (i+1)).rep ((B.I.S (i+1)).cl b' d')) =
      k' b b' ((B.I.S i).rep ((B.I.S i).cl b d)) ((B.I.S (i+1)).rep ((B.I.S (i+1)).cl b' d')) := by
    refine LinearMap.ext fun F => evV_injective B.emb 1 (B.lam (i+1)) D.what₂.embLL (stdFrC _) ?_
    exact (h.kmap ((B.I.S i).cl b d) ((B.I.S (i+1)).cl b' d') F).symm.trans (h'.kmap ((B.I.S i).cl b d) ((B.I.S (i+1)).cl b' d') F)
  rw [← (B.I.S i).mv_smul b d, ← (B.I.S (i+1)).mv_smul b' d', h.equiv, h'.equiv, e]
end GlobalTheory.LvT.Built.Model.KerInh
