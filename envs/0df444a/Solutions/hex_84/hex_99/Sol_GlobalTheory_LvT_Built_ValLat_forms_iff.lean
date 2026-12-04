-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.forms_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:43.852516+00:00
-- url     : https://prove2.me/submissions/edbbf3c2-f949-4280-86d4-0091050b0827

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_0d.hex_61.Thm_GlobalTheory_LvT_Built_ValLat_ev_rho
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a5.hex_3b.Thm_Formalism_L2_Col_evV_injective
import Theorems.hex_65.hex_c0.Thm_Formalism_L2_Col_mem_locW_iff
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (w : D.what₂.places.Pl) (L : (B.I.S i).Cl → Submodule (𝓞 B.E) (Fin (D.R.N i) → B.E))
    (φ : (B.I.S i).Cl → Fr B.emb D.what₂.embLL (D.R.N i) → ℂ) (hφ : φ ∈ (B.I.S i).Fi B.emb D.what₂.embLL (B.lam i)) :
    (∃ x ∈ locW D.what₂.places w ((B.I.S i).latOf B.emb (B.lam i) (B.lf.fam i) fun c => delAtr B.emb (B.lam i) (L c)),
      (B.I.S i).embF B.emb D.what₂.embLL (B.lam i) (B.lf.fam i) x = φ) ↔
    ∀ c, ∃ F ∈ B.valAt w i (L c), φ c = B.ev i F := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ c
    obtain ⟨s, hs, hx⟩ := (D.mem_locW_iff w _ _).1 hx
    exact ⟨x.1 c, (lc_mem_locP _ _ _).2 ⟨s, hs, hx c⟩, rfl⟩
  · intro h
    choose F hF hφF using h
    let := B.I.clFin B.hI i
    let x : (B.I.S i).FormsK B.emb (B.lam i) (B.lf.fam i) := ⟨F, fun c γ => by
      apply evV_injective B.emb 1 (B.lam i) D.what₂.embLL (fr0 B.emb D.what₂.embLL _)
      have h1 := (hφ c).2 γ
      rw [hφF c, ← ev_rho] at h1
      exact h1⟩
    refine ⟨x, (D.mem_locW_iff w _ _).2 ?_, funext fun c => (hφF c).symm⟩
    choose s hs hsm using fun c => (lc_mem_locP _ _ _).1 (hF c)
    refine ⟨∏ c, s c, fun hm => ?_, fun c => ?_⟩
    · obtain ⟨c, -, hc⟩ := (Ideal.IsPrime.prod_mem_iff (hp := (D.plEq w).isPrime)).1 hm
      exact hs c hc
    · have e : (∏ c, s c) = (∏ c' ∈ Finset.univ.erase c, s c') * s c := by
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
      change (∏ c, s c) • F c ∈ _
      rw [e]
      exact (mul_smul _ (s c) (F c)).symm ▸ (delAtr B.emb (B.lam i) (L c)).smul_mem _ (hsm c)
end GlobalTheory.LvT.Built.ValLat
