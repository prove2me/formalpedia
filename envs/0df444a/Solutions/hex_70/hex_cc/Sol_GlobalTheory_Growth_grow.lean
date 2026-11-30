-- Prove2me | solution 1 for GlobalTheory.Growth.grow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:09:38.308105+00:00
-- url     : https://prove2.me/submissions/24115c8b-b002-4c37-aa89-4bfb893ef7ee

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_Growth_restr_toLam
import Theorems.hex_b2.hex_97.Thm_GlobalTheory_Growth_mem_lowIdeal_of_span
import Theorems.hex_15.hex_73.Thm_GlobalTheory_Growth_exists_computes_pos
import Theorems.hex_39.hex_06.Thm_GlobalTheory_Growth_inj_ext
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_Growth_isAuxiliaryPlaceFamily_of_onePlaceExtension
import Theorems.hex_ed.hex_00.Thm_GlobalTheory_Growth_exists_isQ
import Theorems.hex_b5.hex_cb.Thm_GlobalTheory_Growth_compare
import Theorems.hex_a8.hex_d0.Thm_GlobalTheory_Growth_killCompl_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_OrdMul_coeff_mem_of_pow_mul
import Theorems.hex_a3.hex_be.Thm_GlobalTheory_TwSys_toLam_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
namespace GlobalTheory.Growth
theorem _root_.solution : TameLocal → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N)
    (bkP : BKPh X), ThmS bkP → ∀ (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → Grow bkP i s := by
  intro hT D N X bkP hS i s hG hl M R n d A L z P P' c hn hc hM _ hL hSt hE
  have key : ∀ Q', IsQ P' Q' → ∃ Q, IsQ P Q ∧ ∃ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M (Fin R ⊕ Fin n))),
      a ≠ 0 ∧ Computes bkP i s M (fun q => d (P q)) Q Φ := fun Q' hQ' => by
    obtain ⟨Q, hQ⟩ := exists_isQ hQ' hE
    obtain ⟨a, Φ, hΦ, -⟩ := hS i s hG M _ P _ Q (by omega) (isAuxiliaryPlaceFamily_of_onePlaceExtension hSt.1 hE) hQ
    exact ⟨Q, hQ, exists_computes_pos hΦ⟩
  refine ⟨fun h Q' hQ' a' Φ' hΦ' F' hF' => ?_, fun h Q' hQ' a' Φ' hΦ' => ?_⟩
  · obtain ⟨Q, hQ, a, Φ, -, hΦ⟩ := key Q' hQ'
    obtain ⟨u, u0, u1, h1, -⟩ := compare hT.1 hn (by omega) hL hSt hE hQ hQ' hΦ hΦ'
    obtain ⟨F, hF⟩ := toLam_surjective X i M _ Φ.det
    obtain ⟨m, hm, hm'⟩ := h Q hQ a Φ hΦ F hF
    by_contra hno
    push Not at hno
    rw [← hF, ← map_pow, ← map_mul, ← Set.range_const (ι := Unit)] at h1
    refine hm' (GlobalTheory.OrdMul.coeff_mem_of_pow_mul _ (idl i) _ ∅ _ (Set.notMem_empty _) u F c (2 * D.R.r) u0 u1
      (mem_lowIdeal_of_span hl (by omega) le_rfl hc (fun _ => ⟨MvPolynomial.killCompl inj_ext F', killCompl_mem _
        fun m h1 _ => hno _ (by rwa [Finsupp.degree_mapDomain]), by rw [← hF', restr_toLam X i M inj_ext]⟩) h1)
      m hm fun _ h => h.elim)
  · obtain ⟨Q, hQ, a, Φ, ha, hΦ⟩ := key Q' hQ'
    obtain ⟨u, u0, u1, -, h1⟩ := compare hT.1 hn (by omega) hL hSt hE hQ hQ' hΦ hΦ'
    refine h1.imp id fun h1 => ?_
    obtain ⟨b, b', hb⟩ := (h Q hQ a Φ hΦ).resolve_left ha
    obtain ⟨F, hF⟩ := toLam_surjective X i M _ (Φ.adjugate b b')
    obtain ⟨m, hm, hm0, hm'⟩ := hb F hF
    by_contra hno
    push Not at hno
    have h2 := h1 b b'
    rw [← hF, ← map_pow, ← map_mul] at h2
    refine GlobalTheory.OrdMul.coeff_mem_of_pow_mul _ (IsLocalRing.maximalIdeal _) _ {q | ∃ j : Fin R, n + 1 ≤ j.val ∧ q = .inl j} (.inl ⟨n, hn⟩)
      ?_ u F c (2 * D.R.r) u0 u1 (mem_lowIdeal_of_span hl (by omega) Ideal.mul_le_right hc (fun t => ?_) h2) m hm ?_ hm'
    · rintro ⟨j, h3, h4⟩
      rw [← Sum.inl.inj h4] at h3
      exact Nat.not_succ_le_self _ h3
    · obtain ⟨F', hF', h3⟩ := hno t.2 t.1
      refine ⟨MvPolynomial.killCompl inj_ext F', killCompl_mem _ fun m h4 h5 => h3 _ (by rwa [Finsupp.degree_mapDomain])
        fun j hj => ?_, by rw [← hF', restr_toLam X i M inj_ext]⟩
      exact (Finsupp.mapDomain_apply inj_ext m (.inl j)).trans (h5 _ ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, h3, rfl⟩
      exact hm0 j (by omega)
end GlobalTheory.Growth
