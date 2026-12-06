-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.le_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:36.79076+00:00
-- url     : https://prove2.me/submissions/18cb10a8-258a-4631-8fbb-b4d493eb0cd5

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_LvT_Pts_mem_of_f_ne
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution {p p' : LocF.PP Lc n} (hk : p.ker = p'.ker) {e : Fin n → Lc.K} (h : p.1.f e = 1) (h' : p'.1.f e = 1)
    {x : Fin n → Lc.K} (hx : x ∈ p.1.L) : x ∈ p'.1.L ∧ p.1.f x = p'.1.f x := by
  have he := mem_of_f_ne p (h ▸ one_ne_zero)
  have he' := mem_of_f_ne p' (h' ▸ one_ne_zero)
  obtain ⟨a, ha⟩ := Lc.res_surj (p.1.f x)
  have h1 : x + (-a) • e ∈ p.ker := ⟨p.1.L.add_mem hx (p.1.L.smul_mem _ he), by
    rw [p.2.add _ hx _ (p.1.L.smul_mem _ he), p.2.smul _ _ he, h, map_neg, ha]; ring⟩
  rw [hk] at h1
  have e1 : x = (x + (-a) • e) + a • e := by rw [neg_smul]; abel
  refine ⟨e1 ▸ p'.1.L.add_mem h1.1 (p'.1.L.smul_mem _ he'), ?_⟩
  conv_rhs => rw [e1, p'.2.add _ h1.1 _ (p'.1.L.smul_mem _ he'), h1.2, p'.2.smul _ _ he', h', ha]
  ring
end GlobalTheory.LvT.Pts
