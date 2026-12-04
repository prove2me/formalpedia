-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.du_inj_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:34.697901+00:00
-- url     : https://prove2.me/submissions/ff22d7d6-57d4-4180-a1cd-9baae7f2fbc0

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_7f.Thm_GlobalTheory_PerfdLat_dualHom_charHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (m' : D.Cov G.dual) (i : Fin G.height) :
    D.du S G.dual m' (D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S)) = coord D c.dual m' i := by
  rw [← D.du_map]
  have h : dualHom G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) = constHom G.dual.dual (c.dual.t' i) :=
    dualHom_charHom G.dual _
  rw [h, coord_apply]
  set y : D.M S (const p S.R) := D.map S (const p S.R) G.dual.dual (constHom G.dual.dual (c.dual.t' i)) m'
  change D.du S (PDivGroup.mu p S.R) y (D.l S) = D.eCoord S y
  conv_lhs => rw [← D.eCoord_smul y]
  rw [map_smul, LinearMap.smul_apply, D.du_e_l, smul_eq_mul, mul_one]
end GlobalTheory.PerfdLat.OmegaProj
