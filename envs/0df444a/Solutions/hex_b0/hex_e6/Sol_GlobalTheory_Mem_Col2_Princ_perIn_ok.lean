-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.perIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:27:03.002933+00:00
-- url     : https://prove2.me/submissions/82fbac06-349f-4c80-91df-9eb0409cdd67

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_0f.hex_12.Thm_P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
import Theorems.hex_4b.hex_f2.Thm_GlobalTheory_Mem_Col2_iniH_extUH
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_Mem_Col2_extUH_last
import Theorems.hex_10.hex_ea.Thm_GlobalTheory_Mem_Col2_extUH_injective
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_Mem_Col2_tilH_Lsh
import Theorems.hex_aa.hex_e7.Thm_GlobalTheory_Mem_Col2_Princ_lev_eq_one
import Theorems.hex_f6.hex_9b.Thm_GlobalTheory_Mem_Col2_Princ_stepX_ok
import Theorems.hex_9d.hex_66.Thm_Formalism_L2_Col_DecoSet_tilH_smul
import Theorems.hex_81.hex_1e.Thm_Formalism_L2_Col_DecoSet_til_smul
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_e7.hex_b6.Thm_Formalism_L2_Col_piT_dvd_of_mem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}
namespace GlobalTheory.Mem.Col2.Princ
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (sg : X.Tau → DomWeight (R.N R.m - 1)) : (perIn X Pr R u Jt sg).Ok where
  step := stepX_ok hX
  til_smul _ g p := by
    refine PtY.ext' ?_ (funext fun P => absurd P.2 (Finset.notMem_empty _)) (Set.image_empty _).symm
    refine (DecoSet.tilH_smul (N_m_succ R) (g.1, g.2.1.1) p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u)).trans ?_
    rw [lev_eq_one X Pr g.2.1]
    show (extUH (N_m_succ R) g.1, extGH (N_m_succ R) 1) • _ = _
    rw [map_one]
    rfl
  ext_inj _ a b h := Prod.ext (extUH_injective _ (congrArg Prod.fst h))
    (Prod.ext ((lev_eq_one X Pr _).trans (lev_eq_one X Pr _).symm)
      (Subtype.ext (funext fun P => absurd P.2 (Finset.notMem_empty _))))
  gam_ini _ g x := (congrArg (iniH (N_m_succ R)) (toGLm_mulVec (extUH (N_m_succ R) g.1).1 x)).trans
    ((iniH_extUH _ g.1 x).trans (toGLm_mulVec g.1.1 _).symm)
  gam_last _ g x := (congrFun (toGLm_mulVec (extUH (N_m_succ R) g.1).1 x) _).trans (extUH_last _ g.1 x)
  chr_ext _ g := by
    have h1 : g.2.2 = 1 := Subtype.ext (funext fun P => absurd P.2 (Finset.notMem_empty _))
    show (lev X Pr (R.N R.m)).chr 1 * (LevQFam.top X.E X.K (R.N R.m) ∅).chr 1 =
      (lev X Pr (R.N R.m - 1)).chr g.2.1 * (LevQFam.top X.E X.K (R.N R.m - 1) ∅).chr g.2.2
    have h2 : (lev X Pr (R.N R.m - 1)).chr g.2.1 = 1 := (congrArg _ (lev_eq_one X Pr g.2.1)).trans (map_one _)
    have h3 : (LevQFam.top X.E X.K (R.N R.m - 1) ∅).chr g.2.2 = 1 := (congrArg _ h1).trans (map_one _)
    rw [h2, h3, map_one, map_one]
  tz_ne := by
    show star ((Pr.piT u : 𝓞 X.E) : X.E) ≠ 0
    rw [star_ne_zero]
    intro h
    have h1 : Pr.piT u = 0 := RingOfIntegers.ext h
    have h2 := hPr.piT_norm u
    rw [h1, zero_mul] at h2
    exact (hPr.T_prime u).ne_zero (by exact_mod_cast h2.symm)
  Lsh_til _ p x := tilH_Lsh _ p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u)
    (fun P => decoFin_mem_of_mem_divs P.2) (piT_dvd_of_mem hX hPr u) x
  rep_til b p := by
    have hex : ∃ q : PtY (Pr.vT u) Pr.vGs ∅ (Ys.triv X (R.N R.m)),
        Quotient.mk (MulAction.orbitRel (FrmG ((top X Pr R).levG R.m) ((top X Pr R).levQ R.m)) _) q =
        Quotient.mk _ ((perIn X Pr R u Jt sg).til b p) ∧ (top X Pr R).pref u R.m q.1.1 := ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩
    have e : ((chainIn X Pr R u Jt).S R.m).rep (((chainIn X Pr R u Jt).S R.m).cl () ((perIn X Pr R u Jt sg).til b p)) =
        hex.choose := dif_pos hex
    obtain ⟨d, hd⟩ := hex.choose_spec.2 rfl
    refine ⟨(), ⟨(⟨(d, fun P => absurd P.2 (Finset.notMem_empty _)), fun P => absurd P.2 (Finset.notMem_empty _)⟩, ∅), rfl⟩,
      e.trans (PtY.ext' hd (funext fun P => absurd P.2 (Finset.notMem_empty _)) hex.choose.2)⟩
  H_idx _ := (inferInstance : (⊤ : Subgroup _).FiniteIndex)
  H_rat _ g := ⟨g, Subgroup.mem_top _, rfl⟩
end GlobalTheory.Mem.Col2.Princ
