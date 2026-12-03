-- Prove2me | solution 1 for UpperTheory.V.Pa.galOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:31:41.190571+00:00
-- url     : https://prove2.me/submissions/d071633f-af29-4c3d-915c-0691018b1682

import Definitions.hex_5b.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_S6
import Definitions.hex_73.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlCSmul
import Definitions.hex_82.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_SelmerRankBoundLaurent
import Definitions.hex_f6.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EvenCocyclesLiftLaurent
import Definitions.hex_1f.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_SelmerSpannedByKappaLaurentAlt
import Definitions.hex_b1.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_PresOut0
import Definitions.hex_a3.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_CotangentIndependentOfResidues
import Definitions.hex_0a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DiscImp
import Definitions.hex_e5.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_RfEx
import Definitions.hex_5e.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OoExKer
import Definitions.hex_6b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_GalOut
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e0.hex_58.Thm_UpperTheory_V_Pa_discImp
import Theorems.hex_1c.hex_75.Thm_UpperTheory_V_Pa_k1F
import Theorems.hex_72.hex_ac.Thm_UpperTheory_V_Pa_k2F
import Theorems.hex_79.hex_54.Thm_UpperTheory_V_Pa_k3F
import Theorems.hex_74.hex_2f.Thm_UpperTheory_V_Pa_ooEx
import Theorems.hex_05.hex_5b.Thm_UpperTheory_V_Pa_pres
import Theorems.hex_4b.hex_d6.Thm_UpperTheory_V_Pa_presOut0
import Theorems.hex_14.hex_38.Thm_UpperTheory_V_Pa_presOut1
import Theorems.hex_6e.hex_e7.Thm_UpperTheory_V_Pa_rfEx
import Theorems.hex_1e.hex_fe.Thm_UpperTheory_V_Pa_s6
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Pa
private theorem ctx_out {l : ℕ} [Fact l.Prime] (S : Ctx l) (D0 : ℕ) (h1 : K1 S.h S.k D0) (h2 : K2 S.h S.k) (h3 : K3 S.h S.k)
    (Z Q : Ideal S.Bh) (hZ : Z.IsPrime) (hQ : Q.IsPrime) (hs : DiscSt (S.u.D.map (algebraMap S.B S.Bh)) Z)
    (hd : ((1 + D0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (S.Bh ⧸ Z))
    (hq : DiscSt (S.u.D.map (algebraMap S.B S.Bh)) Q ∨ NonSS S.P.ker (algebraMap S.B S.Bh) Q) : Z ≤ Q := by
  obtain ⟨X, m, c, hX, hm, hc, hg, hr⟩ := pres l S D0 (k1F l _ _ _ S.h _ _ S.k D0 h1) (k2F l _ _ _ S.h _ _ S.k h2)
    (k3F l _ _ _ S.h _ _ S.k h3)
  by_cases ha : S.x.a = S.n
  · have hN := S.U.typeI ha
    have hi : ired S.U.N = ⊥ := by
      refine le_bot_iff.1 (Ideal.span_le.2 ?_)
      rintro b ⟨y, hy, z, -, e⟩
      rw [hN, Submodule.mem_bot] at hy
      rw [hy, zero_mul] at e
      exact S.U.inj (by rw [← e, map_zero])
    refine presOut0 S.OO S.Bh D0 X hX ?_ Z Q hZ hQ hd
    simpa only [Ctx.J2, hi, sup_bot_eq] using hg
  · haveI := S.U.fin
    refine presOut1 S.OO S.Bh S.U.AA S.U.N S.U.inj S.U.compl S.U.mul_mem D0 S.k.g X m c hX hm hc hg hr Z Q hZ hQ hd
      ((discImp l S Z hZ hs).resolve_left ha) ?_
    rcases hq with hq | hq
    · exact Or.inl ((discImp l S Q hQ hq).resolve_left ha)
    · exact Or.inr (S.U.thick Q hQ hq)
end UpperTheory.V.Pa
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution : GalOut := by
  intro l _ L G G0 h n x k O _ _ _ hO _ _ r B _ _ _ u P Bh _ _ _ D0 hl hc h1 h2 h3 Z Q hZ hQ hs hd hq
  haveI := hO.complete
  obtain ⟨rF, hf, hk⟩ := rfEx x.K O B Bh P.f hc
  obtain ⟨U⟩ := s6 l L G G0 h n x O r B u P Bh rF hl hc hf hk
  obtain ⟨OO, i1, i2, i3, i4, i5, i6, a1, a2, a3, a4⟩ := ooEx x.K O B Bh P.f P.s rF P.surj P.f_s hc hf
  exact ctx_out
    { odd := hl, L := L, G := G, G0 := G0, h := h, n := n, x := x, k := k, O := O, r := r, B := B, u := u, P := P, Bh := Bh,
      cpl := hc, rF := rF, rF_f := hf, rF_ker := hk, U := U, OO := OO, d6 := i6, oo_A := a1, oo_O := a2, ordinaryPointSection := a3, oo_surj := a4 }
    D0 h1 h2 h3 Z Q hZ hQ hs hd hq
end UpperTheory.V.Pa
