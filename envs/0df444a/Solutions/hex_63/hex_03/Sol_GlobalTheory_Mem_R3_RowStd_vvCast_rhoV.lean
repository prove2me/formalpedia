-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowStd.vvCast_rhoV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:41.952475+00:00
-- url     : https://prove2.me/submissions/33cbc5ad-fd2e-442b-aea8-fc110d277552

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamRdefEqSgTrue
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowActSmulOfWeight
import Definitions.hex_2a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSelfDualLatticeCoordsIffIntegralPosSpace
import Definitions.hex_4d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VvCastBVVRepr
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_Mem_R3_RowStd_vvCast_self
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open NumberField Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowStd
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] {n n' : ℕ}
namespace GlobalTheory.Mem.R3.RowStd
theorem _root_.solution (emb : ι → E →+* K) (h : n = n') (lam : ι → DomWeight n) (lam' : ι → DomWeight n')
    (hl : SameWt h lam lam') (g : GL (Fin n) E) (g' : GL (Fin n') E) (hg : MatEq g' g) (v : VV K lam) :
    vvCast h lam lam' hl (rhoV emb lam g v) = rhoV emb lam' g' (vvCast h lam lam' hl v) := by
  subst h
  have e := sameWt_eq lam lam' hl
  subst e
  have hg' : g' = g := Units.ext (Matrix.ext fun i j => hg.2 i j i j rfl rfl)
  subst hg'
  rw [vvCast_self]
  rfl
end GlobalTheory.Mem.R3.RowStd
