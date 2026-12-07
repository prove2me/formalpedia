-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.pair_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:10.008085+00:00
-- url     : https://prove2.me/submissions/5d62664d-859e-4c73-8e18-3516794c068d

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_56.hex_98.Thm_GlobalTheory_LvT_Pts_redL_add
import Theorems.hex_fd.hex_a3.Thm_GlobalTheory_LvT_Pts_redL_smul
import Theorems.hex_f8.hex_1e.Thm_GlobalTheory_LvT_Pts_inv_smul_mem_of_redL
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_LvT_Pts_mem_of_f_ne
import Theorems.hex_47.hex_41.Thm_GlobalTheory_LvT_Pts_eq_of_ker
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_LvT_Pts_TAt_ne
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_LvT_Pts_TAt_move
import Theorems.hex_a6.hex_a9.Thm_GlobalTheory_LvT_Pts_mem_pair_ker
import Theorems.hex_5f.hex_0d.Thm_Formalism_L2_Col_Deco_Ok_dnN_up
import Theorems.hex_5f.hex_4f.Thm_Formalism_L2_Col_Deco_Ok_up_f_inv
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (h : TAt T ST) {d : Deco E n ST ∅} (hd : d.Ok) (P : ST) {x x' : Sp E n} (hx' : x' ∈ d.N)
    (hf : d.f P x' = 1) (hr : redL d.N P.1 x' = redL d.N P.1 x) {p₁ : LocF.PP (locF (h.unif P)) n}
    (hp : (pair (h.unif P) d hd).IsUp x p₁) (hu : (d.up P (T : 𝓞 E) x').Ok) : pair (h.unif P) _ hu = p₁ := by
  obtain ⟨hx, hk, h1⟩ := hp
  have hx'' : x' ∈ localization₂ P.1.asIdeal d.N := le_locP _ _ hx'
  refine eq_of_ker (e := (T : E)⁻¹ • x') ?_ ?_ ?_
  · rw [hk]
    ext y
    rw [mem_pair_ker _ (h.ne P), hd.dnN_up P (h.move P) (h.unif P).mem (h.unif P).nsq hx' hf]
    rfl
  · have := hd.up_f_inv P (h.move P) (h.unif P).mem (h.unif P).nsq hx' hf
    rw [map_natCast] at this
    exact this
  · have hneg : (-1 : valO P.1) • x ∈ localization₂ P.1.asIdeal d.N := (locO P.1 d.N).smul_mem _ hx
    have h0 : redL d.N P.1 (x' + (-1 : valO P.1) • x) = 0 := by
      rw [redL_add hx'' hneg, redL_smul _ hx, hr, map_neg, map_one, neg_one_smul, add_neg_cancel]
    have h2 : (T : E)⁻¹ • (x' + (-1 : valO P.1) • x) ∈ p₁.ker := by
      rw [hk]
      exact inv_smul_mem_of_redL (h.unif P) ((localization₂ _ _).add_mem hx'' hneg) h0
    have e : (T : E)⁻¹ • x' = (T : E)⁻¹ • (x' + (-1 : valO P.1) • x) + (T : E)⁻¹ • x := by
      rw [neg_one_smul, ← smul_add]; congr 1; abel
    rw [e, p₁.2.add _ h2.1 _ (mem_of_f_ne p₁ (h1 ▸ one_ne_zero)), h2.2, zero_add]
    exact h1
end GlobalTheory.LvT.Pts
