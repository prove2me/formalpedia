-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.bc_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T11:00:01.944553+00:00
-- url     : https://prove2.me/submissions/0476e4b3-ca01-4d67-a5b4-6212bcc22cda

import Mathlib
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Definitions.hex_4b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelTensorWittComparison
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_CompanionTheory_BcAcris_pull_comm
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_f4.hex_81.Thm_GlobalTheory_CompanionTheory_BaseAcris_cris_surjective
import Theorems.hex_75.hex_21.Thm_GlobalTheory_CompanionTheory_BcAcris_cov_of_sm
import Theorems.hex_3e.hex_8a.Thm_GlobalTheory_CompanionTheory_BcAcris_cris_ker
import Theorems.hex_4e.hex_73.Thm_GlobalTheory_CompanionTheory_BcAcris_cris_surjective
import Theorems.hex_63.hex_12.Thm_GlobalTheory_CompanionTheory_BcAcris_l_nil
import Theorems.hex_3c.hex_72.Thm_GlobalTheory_CompanionTheory_BcAcris_oB_bot
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_CompanionTheory_BcAcris_sqC_toQ
import Theorems.hex_1c.hex_d6.Thm_GlobalTheory_CompanionTheory_BcAcris_st_all
import Theorems.hex_b3.hex_a4.Thm_GlobalTheory_CompanionTheory_BcAcris_tens_change
import Theorems.hex_0b.hex_d8.Thm_GlobalTheory_CompanionTheory_BcAcris_toQ_pull_bijective
import Theorems.hex_a7.hex_a6.Thm_GlobalTheory_CompanionTheory_BcCov_leC_bot
import Theorems.hex_da.hex_7f.Thm_GlobalTheory_CompanionTheory_BcCov_leC_top
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_be.hex_34.Thm_GlobalTheory_T_flat_acris_truncated_witt
import Theorems.hex_01.hex_c2.Thm_GlobalTheory_T_nilpotent_identity_morphism_compat
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
set_option maxHeartbeats 12000000
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K), M.Sm → ∀ j n,
    Tens (WittVector l r.k) (N := fun _ : Unit => AW r) (M := fun _ => (Wc.HS l (B.schFn M.p) r.ρ j).M n)
      (M' := Mid.HM r M n j) fun _ a y => idA r a • bWL r M n j y := by
  intro l _ K r M hM j n
  letI := (Mid.wn r n).toAlgebra
  haveI : Module.Flat (Wc.Wm l r.k n) ((base l).Acr n) := GlobalTheory.T.flat_acris_truncated_witt r n
  obtain ⟨U⟩ := cov_of_sm M hM
  let m := nm r M n
  let Q : ObjectProperty (Thick (nlFun (Wc.pd l r.k n) l M.X M.p ((Wc.res l r.k n).comp r.ρ))) := St ⊤ {⊤}
  let Q' : ObjectProperty (Thick (nlFun (B.DD true (base l) n) l M.X M.p (Mid.κm r n))) := St ⊤ {⊤}
  have hQ : ∀ T, Q T := st_all
  have hQ' : ∀ T, Q' T := st_all
  have h : ∀ T, Q' T → Q ((m.mor l).functor.obj T) := fun T _ => hQ _
  have ha : ∀ a, (m.smor Q Q' h).LeC a (oT Q) (oT Q') := fun a => GlobalTheory.CompanionTheory.BcCov.leC_top _ a _ _ (oT_top Q')
  have hb : ∀ a, (m.smor Q Q' h).LeC a (oB Q) (oB Q') := fun a => GlobalTheory.CompanionTheory.BcCov.leC_bot _ a _ _ fun T => oB_bot Q _
  have T := GlobalTheory.T.nilpotent_identity_morphism_compat (Fact.out : l.Prime).ne_zero (l_nil r n) m rfl rfl U Q Q' rfl rfl h ha hb j
  refine tens_change (A := AW r) (Ideal.Quotient.mk _) ((base l).cris n) (cris_surjective n) (fun w => rfl)
    Ideal.Quotient.mk_surjective ((l : WittVector l r.k) ^ n)
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)) ?_
    ((toQ Q (Ideal.Quotient.mk _)).pull j) (toQ_pull_bijective Q _ hQ j)
    ((toQ Q' ((base l).cris n)).pull j).toAddMonoidHom (toQ_pull_bijective Q' _ hQ' j)
    _ _ ?_ T
  · intro a h0
    obtain ⟨b, hb'⟩ := cris_ker n a h0
    refine ⟨b, hb'.trans ?_⟩
    change _ = r.w _ * b
    rw [map_pow, map_natCast]
  · intro a y
    have key := sqC_toQ m Q Q' h (Ideal.Quotient.mk _) ((base l).cris n) r.w (Mid.wn_mk r n) ((base l).cris n a)
      (ha _) (hb _) j y
    exact (pull_comm r M j n Q' a y).trans key.symm
end GlobalTheory.CompanionTheory.BcAcris
