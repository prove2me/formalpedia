-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JLatOf.hecke_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:47:44.629042+00:00
-- url     : https://prove2.me/submissions/2ddde735-0718-40f8-bee3-61358c2e8e24

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_07.hex_7f.Thm_PositivityTheory_Rg_Rs_JLatOf_rho_eq_of_mk
import Theorems.hex_14.hex_76.Thm_PositivityTheory_Rg_Rs_JLatOf_mk_eq_iff
import Theorems.hex_49.hex_b4.Thm_PositivityTheory_Rg_Rs_JLatOf_vv_eq
import Theorems.hex_2d.hex_7f.Thm_PositivityTheory_Rg_Rs_JLatOf_vv_exists
import Theorems.hex_d9.hex_b9.Thm_PositivityTheory_Rg_Rs_JLatOf_Tj_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_5e.hex_08.Thm_PositivityTheory_Rg_Rs_JLatOf_finrank_Mj
import Theorems.hex_7b.hex_2f.Thm_PositivityTheory_Rg_Rs_JLatOf_finrank_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {ϖ : w.adicCompletion E}
open Classical
namespace PositivityTheory.Rg.Rs.JLatOf
theorem _root_.solution (hϖ : IsUnifV E w ϖ) {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    (ρ : Representation ℂ (GL (Fin N) (w.adicCompletion E)) V) (x : V)
    (hx : ∀ κ ∈ GLint (Fin N) (Ov E w), ρ κ x = x) (j : ℕ) (hj : j ≤ N) :
    GlobalTheory.LFun.heckeVec ρ (GlobalTheory.LFun.KGL w N) (Tj ℂ N (Ov E w) ϖ j) x =
      ∑ᶠ (M : Submodule (Res E w) (Fin N → Res E w)) (_ : finrank (Res E w) M + j = N), vv hϖ N ρ x M := by
  set K := GLint (Fin N) (Ov E w) with hK
  set T : Set (GL (Fin N) (w.adicCompletion E) ⧸ K) :=
    {c | ∃ a ∈ K, ∃ b ∈ K, c.out = a * dd hϖ N j * b} with hT
  have hA : GlobalTheory.LFun.heckeVec ρ K (Tj ℂ N (Ov E w) ϖ j) x = ∑ᶠ c ∈ T, ρ c.out x := by
    rw [GlobalTheory.LFun.heckeVec, finsum_mem_def]
    congr 1
    funext c
    rw [Tj_apply hϖ j, Set.indicator_apply]
    split_ifs with h1 h2 h2
    · rw [one_smul]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [zero_smul]
  rw [hA]
  let γM : Submodule (Res E w) (Fin N → Res E w) → K := fun M => (vv_exists w M).choose
  have hγM : ∀ M, gmap (tjcosets_red (Ov E w) N (γM M)) (Mj (Res E w) N (N - finrank (Res E w) M)) = M :=
    fun M => (vv_exists w M).choose_spec
  have hs : ∀ M : Submodule (Res E w) (Fin N → Res E w), finrank (Res E w) M + j = N →
      gmap (tjcosets_red (Ov E w) N (γM M)) (Mj (Res E w) N j) = M := by
    intro M hM
    have := hγM M
    rwa [show N - finrank (Res E w) M = j by omega] at this
  let e : Submodule (Res E w) (Fin N → Res E w) → GL (Fin N) (w.adicCompletion E) ⧸ K :=
    fun M => QuotientGroup.mk (((γM M) : GL (Fin N) (w.adicCompletion E)) * dd hϖ N j)
  symm
  refine finsum_mem_eq_of_bijOn (s := {M : Submodule (Res E w) (Fin N → Res E w) | finrank (Res E w) M + j = N})
    (t := T) e ⟨?_, ?_, ?_⟩ ?_
  · intro M _
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K (((γM M) : GL (Fin N) (w.adicCompletion E)) * dd hϖ N j)
    exact ⟨_, (γM M).2, _, h.2, hh⟩
  · intro M hM M' hM' hMM
    exact (hs M hM).symm.trans (((mk_eq_iff hϖ j _ _).1 hMM).trans (hs M' hM'))
  · rintro c ⟨a, ha, b, hb, hc⟩
    have hM : finrank (Res E w) (gmap (tjcosets_red (Ov E w) N ⟨a, ha⟩) (Mj (Res E w) N j)) + j = N := by
      rw [finrank_gmap, finrank_Mj N j hj]
      omega
    refine ⟨gmap (tjcosets_red (Ov E w) N ⟨a, ha⟩) (Mj (Res E w) N j), hM, ?_⟩
    show QuotientGroup.mk _ = c
    rw [(mk_eq_iff hϖ j _ ⟨a, ha⟩).2 (hs _ hM), ← QuotientGroup.out_eq' c, hc, QuotientGroup.eq]
    show (a * dd hϖ N j)⁻¹ * (a * dd hϖ N j * b) ∈ K
    have e2 : (a * dd hϖ N j)⁻¹ * (a * dd hϖ N j * b) = b := by group
    rw [e2]
    exact hb
  · intro M hM
    show vv hϖ N ρ x M = ρ (e M).out x
    rw [vv_eq hϖ ρ x hx hj (γM M) M (hs M hM)]
    exact rho_eq_of_mk ρ K x hx (QuotientGroup.out_eq' (e M)).symm
end PositivityTheory.Rg.Rs.JLatOf
