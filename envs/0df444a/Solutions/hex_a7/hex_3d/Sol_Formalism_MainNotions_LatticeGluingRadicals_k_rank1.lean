-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_rank1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:32:56.152303+00:00
-- url     : https://prove2.me/submissions/3e8bca98-c263-4fb0-a626-a0922adfee76

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_31.hex_5e.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_nrm_real
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_1a.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_card_quot_le
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_8d.hex_b0.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_detIndexG
import Theorems.hex_a2.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_starInt
import Theorems.hex_1c.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_absNorm
import Theorems.hex_d7.hex_45.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_spanE_cyc
import Theorems.hex_b3.hex_7c.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_latDet_cyc
import Theorems.hex_0a.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_rank1_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) (a : S.V →ₗ[E] E) {l : Submodule E S.V} (hnd : l ⊓ orth S l = ⊥)
    (hinj : ∀ x ∈ l, a x = 0 → x = 0) (hne : l ≠ ⊥) {L : Submodule (𝓞 E) S.V} (hfg : L.FG)
    (hspan : spanE S L = l) (κ : (E →+* ℂ) → ℝ) (hκ : ∀ τ, 0 < κ τ) (Tr : ℝ) (hT : 0 < Tr)
    (harch : ∀ x ∈ l, ∀ τ : E →+* ℂ, Tr * ‖τ (a x)‖ ^ 2 ≤ κ τ ^ 2 * nrm S τ x) :
    Real.sqrt (∏ _τ : E →+* ℂ, Tr) /
      ((g_idx L (L ⊓ (k_O E).comap (a.restrictScalars (𝓞 E))) : ℝ) * ∏ τ : E →+* ℂ, κ τ) ≤ latDet S L := by
  have hLne : L ≠ ⊥ := by
    rintro rfl
    apply hne
    rw [← hspan]
    unfold spanE
    simp
  obtain ⟨s₁, hs₁, hs₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  obtain ⟨p, q, hq, e⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (a s₁)
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hq1 : (algebraMap (𝓞 E) E q) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).2 hq0
  set s₀ : S.V := q • s₁ with hs₀def
  have hs₀L : s₀ ∈ L := L.smul_mem q hs₁
  have hs₀E : s₀ = (algebraMap (𝓞 E) E q) • s₁ := (IsScalarTower.algebraMap_smul E q s₁).symm
  have hs₀0 : s₀ ≠ 0 := by rw [hs₀E]; exact smul_ne_zero hq1 hs₁0
  have has₀ : a s₀ = algebraMap (𝓞 E) E p := by
    rw [hs₀E, map_smul, smul_eq_mul, ← e]; field_simp
  have hs₀l : s₀ ∈ l := by rw [← hspan]; exact g_le_span L hs₀L
  have hp1 : (algebraMap (𝓞 E) E p) ≠ 0 := by
    intro h; rw [h] at has₀; exact hs₀0 (hinj s₀ hs₀l has₀)
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hnrm : ∀ τ : E →+* ℂ, 0 < nrm S τ s₀ := by
    intro τ
    have h := harch s₀ hs₀l τ
    have h1 : 0 < Tr * ‖τ (a s₀)‖ ^ 2 := by
      have : τ (a s₀) ≠ 0 := by rw [has₀]; exact (map_ne_zero τ).2 hp1
      positivity
    have h2 : 0 < κ τ ^ 2 * nrm S τ s₀ := lt_of_lt_of_le h1 h
    exact (pos_iff_pos_of_mul_pos h2).1 (by have := hκ τ; positivity)
  have hc₀ : S.hT s₀ s₀ ≠ 0 := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    intro h
    have := hnrm τ
    simp [nrm, h] at this
  have hle : Submodule.span (𝓞 E) {s₀} ≤ L := (Submodule.span_singleton_le_iff_mem _ _).2 hs₀L
  have hrep : ∀ x ∈ l, x = (a x / algebraMap (𝓞 E) E p) • s₀ := by
    intro x hx
    have h1 : x - (a x / algebraMap (𝓞 E) E p) • s₀ ∈ l := sub_mem hx (l.smul_mem _ hs₀l)
    have h2 : a (x - (a x / algebraMap (𝓞 E) E p) • s₀) = 0 := by
      rw [map_sub, map_smul, has₀, smul_eq_mul]; field_simp; ring
    exact sub_eq_zero.1 (hinj _ h1 h2)
  have hsp : spanE S L = spanE S (Submodule.span (𝓞 E) {s₀}) := by
    rw [hspan, k_spanE_cyc]
    apply le_antisymm
    · intro x hx
      rw [hrep x hx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hs₀l
  have hdi := g_detIndexG (S := S) g_starInt L (Submodule.span (𝓞 E) {s₀}) hle hfg hsp
    (by rw [hspan]; exact hnd)
  set L₀ : Submodule (𝓞 E) S.V := L ⊓ (k_O E).comap (a.restrictScalars (𝓞 E)) with hL₀
  have hML₀ : Submodule.span (𝓞 E) {s₀} ≤ L₀ := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨hs₀L, ?_⟩
    show a s₀ ∈ k_O E
    rw [has₀]
    exact Submodule.mem_one.2 ⟨p, rfl⟩
  have hmul := g_idx_mul hML₀ (inf_le_left : L₀ ≤ L)
  have hpos : 0 < g_idx L (Submodule.span (𝓞 E) {s₀}) := g_idx_pos hfg (g_Comm_of_span hfg (le_of_eq hsp))
  have hNr : 0 < g_idx L L₀ := by
    rcases Nat.eq_zero_or_pos (g_idx L L₀) with h | h
    · rw [h, mul_zero] at hmul; omega
    · exact h
  have hbot : Ideal.span {p} ≠ ⊥ := by simpa using hp0
  have hfinq : Finite (𝓞 E ⧸ Ideal.span {p}) := Ideal.finiteQuotientOfFreeOfNeBot _ hbot
  have h5 : g_idx L₀ (Submodule.span (𝓞 E) {s₀}) ≤ Ideal.absNorm (Ideal.span {p}) := by
    have hch : ∀ s : L₀, ∃ y : 𝓞 E, algebraMap (𝓞 E) E y = a (s : S.V) := fun s => Submodule.mem_one.1 s.2.2
    choose y hy using hch
    have := g_card_quot_le ((Submodule.span (𝓞 E) {s₀}).comap L₀.subtype)
      (fun s : L₀ => (Ideal.Quotient.mk (Ideal.span {p}) (y s))) (by
        intro s s' hss
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hss
        obtain ⟨t, ht⟩ := hss
        show (s : S.V) - (s' : S.V) ∈ Submodule.span (𝓞 E) {s₀}
        have hl1 : (s : S.V) - (s' : S.V) - t • s₀ ∈ l := by
          refine sub_mem (sub_mem ?_ ?_) ?_
          · rw [← hspan]; exact g_le_span L s.2.1
          · rw [← hspan]; exact g_le_span L s'.2.1
          · rw [← hspan]; exact g_le_span L (L.smul_mem t hs₀L)
        have hz : a ((s : S.V) - (s' : S.V) - t • s₀) = 0 := by
          rw [map_sub, map_sub, ← hy s, ← hy s', ← IsScalarTower.algebraMap_smul E t s₀, map_smul, has₀,
            smul_eq_mul, ← map_sub, ← map_mul, ht, sub_self]
        have := sub_eq_zero.1 (hinj _ hl1 hz)
        rw [this]
        exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _))
    exact this
  have hM : latDet S (Submodule.span (𝓞 E) {s₀}) = Real.sqrt (∏ τ : E →+* ℂ, nrm S τ s₀) := by
    rw [k_latDet_cyc hc₀]
    congr 1
    apply Finset.prod_congr rfl
    intro τ _
    rw [c_nrm_real hc τ s₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hnrm τ)]
  have hPpos : 0 < ∏ τ : E →+* ℂ, ‖τ (p : E)‖ :=
    Finset.prod_pos fun τ _ => norm_pos_iff.2 ((map_ne_zero τ).2 hp1)
  have hKpos : 0 < ∏ τ : E →+* ℂ, κ τ := Finset.prod_pos fun τ _ => hκ τ
  have hlow : Real.sqrt (∏ _τ : E →+* ℂ, Tr) * (∏ τ : E →+* ℂ, ‖τ (p : E)‖) / (∏ τ : E →+* ℂ, κ τ) ≤
      latDet S (Submodule.span (𝓞 E) {s₀}) := by
    rw [hM]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt (Finset.prod_nonneg fun _ _ => hT.le), ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro τ _
      have := hκ τ
      positivity
    · intro τ _
      have h := harch s₀ hs₀l τ
      rw [has₀] at h
      rw [div_le_iff₀ (by have := hκ τ; positivity), mul_comm (nrm S τ s₀)]
      exact h
  refine k_rank1_real (latDet S L) (latDet S (Submodule.span (𝓞 E) {s₀}))
    (g_idx L (Submodule.span (𝓞 E) {s₀}) : ℝ) (g_idx L₀ (Submodule.span (𝓞 E) {s₀}) : ℝ) (g_idx L L₀ : ℝ)
    (∏ τ : E →+* ℂ, ‖τ (p : E)‖) (∏ τ : E →+* ℂ, κ τ) (Real.sqrt (∏ _τ : E →+* ℂ, Tr))
    (Real.sqrt_nonneg _) hPpos hKpos (by exact_mod_cast hNr) hdi (by exact_mod_cast hmul.symm) ?_ hlow
  rw [← k_absNorm]
  exact_mod_cast h5
end Formalism.MainNotions.LatticeGluingRadicals
