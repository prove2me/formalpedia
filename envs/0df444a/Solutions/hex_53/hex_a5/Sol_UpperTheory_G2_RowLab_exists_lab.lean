-- Prove2me | solution 1 for UpperTheory.G2.RowLab.exists_lab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:49.065524+00:00
-- url     : https://prove2.me/submissions/a0820f90-584a-4c14-b171-72b99d02d7ae

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_3b.hex_d1.Thm_UpperTheory_G2_RowLab_Hyp_gmEx
import Theorems.hex_a9.hex_69.Thm_P2M_UpperTheory_G2_RowLab_Sep_cmEmbeddings_integral_and_distinct_mod_maximal__228dc495af49
import Theorems.hex_d5.hex_66.Thm_UpperTheory_G2_RowLab_exists_idempotent
import Theorems.hex_68.hex_70.Thm_UpperTheory_G2_RowLab_pos_add
import Theorems.hex_b9.hex_9f.Thm_UpperTheory_G2_RowLab_pos_mod
import Theorems.hex_29.hex_d0.Thm_UpperTheory_G2_RowLab_inPsi_conj_iff
import Theorems.hex_fa.hex_73.Thm_UpperTheory_G2_RowLab_embK_conj_bar
import Theorems.hex_9b.hex_43.Thm_UpperTheory_G2_RowLab_conj_conj
import Theorems.hex_60.hex_ba.Thm_UpperTheory_G2_RowLab_tauN_mod
import Theorems.hex_1d.hex_4e.Thm_UpperTheory_G2_RowLab_tauN_add
import Theorems.hex_4e.hex_82.Thm_UpperTheory_G2_RowLab_tauN_ord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace UpperTheory.G2.RowLab
theorem _root_.solution {lv : Level H} (c : Coeff lv) (N : NumDatum) (pl : RPl N.R → (E →+* ℂ)) (hinj : Function.Injective pl)
    (hpsi : ∀ τ, InPsi H τ ↔ ∃ z, pl z = τ) (T : CDVR) (io : c.F →+* T.Fr) (C : Type) [Field C] [CharZero C] (V : VF C)
    (ι : T.Fr →+* C) (hι : EmbOK T V ι)
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) (h2 : V.l ≠ 2)
    (hunr : ¬ (V.l : ℤ) ∣ NumberField.discr E)
    (hf : ∀ (w : RPl N.R) (x : 𝓞 E), V.MM (emA3 io ι (ComplexEmbedding.conjugate (pl (N.pos V.l w 1))) x -
        emA3 io ι (pl w) x ^ V.l))
    (ho : Odd (N.ordP V.l)) (Z : Finset (RPl N.R))
    (hZ : ∀ z' : RPl N.R, ∃! p : RPl N.R × ZMod (N.ordP V.l), p.1 ∈ Z ∧ N.pos V.l p.1 p.2.val = z') (n j₁ j₂ : ℕ) :
    ∃ lab : Formalism.L2.FormalSeriesBounds.LabS E C {z // z ∈ Z} (2 * N.ordP V.l), LabSArith V io ι lab ∧
      lab.hd = (N.ordP V.l : ZMod (2 * N.ordP V.l)) ∧ lab.n = n ∧ lab.j = j₁ ∧ lab.j' = j₂ ∧
      (∀ o g s, lab.big o g s ↔ (Even s.val ↔ g = 0)) ∧
      (∀ o s, lab.tau o s = if Even s.val then pl (N.pos V.l o.1 s.val) else ComplexEmbedding.conjugate (pl (N.pos V.l o.1 s.val))) ∧
      Function.Surjective (fun x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l) => lab.tau x.1 x.2) := by
  have hpos : 0 < N.ordP V.l := Nat.pos_of_ne_zero (NeZero.ne _)
  have hin : ∀ z, InPsi H (pl z) := fun z => (hpsi _).2 ⟨z, rfl⟩
  have hne : ∀ z z', pl z ≠ ComplexEmbedding.conjugate (pl z') := fun z z' h =>
    (inPsi_conj_iff (pl z')).1 (h ▸ hin z) (hin z')
  have hcinj : Function.Injective (ComplexEmbedding.conjugate : (E →+* ℂ) → (E →+* ℂ)) :=
    (ComplexEmbedding.involutive_conjugate E).injective
  let tau : {z // z ∈ Z} → ZMod (2 * N.ordP V.l) → (E →+* ℂ) := fun o s => tauN N pl V.l o.1 s.val
  have htinj : Function.Injective fun x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l) => tau x.1 x.2 := by
    rintro ⟨z, s⟩ ⟨z', s'⟩ h
    have main : N.pos V.l z.1 s.val = N.pos V.l z'.1 s'.val → (Even s.val ↔ Even s'.val) → (z, s) = (z', s') := by
      intro h1 h2
      have := (hZ (N.pos V.l z'.1 s'.val)).unique (y₁ := (z.1, (s.val : ZMod (N.ordP V.l))))
        (y₂ := (z'.1, (s'.val : ZMod (N.ordP V.l))))
        ⟨z.2, by dsimp only; rw [ZMod.val_natCast, pos_mod, h1]⟩ ⟨z'.2, by dsimp only; rw [ZMod.val_natCast, pos_mod]⟩
      obtain ⟨a, b⟩ := Prod.mk.inj this
      obtain rfl := Subtype.ext a
      have b1 : s.val ≡ s'.val [MOD N.ordP V.l] := (ZMod.natCast_eq_natCast_iff _ _ _).1 b
      have b2 : s.val ≡ s'.val [MOD 2] := by
        rw [Nat.even_iff, Nat.even_iff] at h2
        unfold Nat.ModEq
        omega
      have b3 : s.val ≡ s'.val [MOD 2 * N.ordP V.l] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.2 ho)).1 ⟨b2, b1⟩
      have b4 := (ZMod.natCast_eq_natCast_iff _ _ _).2 b3
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at b4
      rw [b4]
    dsimp only [tau, tauN] at h
    by_cases a : Even s.val <;> by_cases b : Even s'.val
    · rw [if_pos a, if_pos b] at h
      exact main (hinj h) (by tauto)
    · rw [if_pos a, if_neg b] at h
      exact absurd h (hne _ _)
    · rw [if_neg a, if_pos b] at h
      exact absurd h.symm (hne _ _)
    · rw [if_neg a, if_neg b] at h
      exact main (hinj (hcinj h)) (by tauto)
  have hd0 : (N.ordP V.l : ZMod (2 * N.ordP V.l)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hpos h
    omega
  have hd2 : (N.ordP V.l : ZMod (2 * N.ordP V.l)) + (N.ordP V.l : ZMod (2 * N.ordP V.l)) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have hconj : ∀ o a, ComplexEmbedding.conjugate (tau o a) = tau o (a + (N.ordP V.l : ZMod (2 * N.ordP V.l))) := by
    intro o a
    dsimp only [tau]
    rw [tauN_add, tauN_ord N pl V.l ho]
  have hfrob : ∀ o a x, V.MM (emA3 io ι (tau o (a + 1)) x - emA3 io ι (tau o a) x ^ V.l) := by
    intro o a x
    have e := tauN_add N pl V.l o.1 a 1
    rw [Nat.cast_one] at e
    dsimp only [tau]
    rw [e]
    unfold tauN
    rw [← pos_add]
    by_cases h : Even a.val
    · rw [if_pos h, if_neg (fun hh => Nat.even_add_one.1 hh h)]
      exact hf _ _
    · rw [if_neg h, if_pos (Nat.even_add_one.2 h)]
      have := hf (N.pos V.l o.1 a.val) (H.bar x)
      simp only [emA3, RingHom.comp_apply, embK_conj_bar, conj_conj] at this ⊢
      exact this
  have hsep : ∀ x x' : {z // z ∈ Z} × ZMod (2 * N.ordP V.l), x ≠ x' →
      ∃ a : 𝓞 E, V.v (emA3 io ι (tau x.1 x.2) a - emA3 io ι (tau x'.1 x'.2) a) = 0 := fun x x' hx =>
    (Sep.cmEmbeddings_integral_and_distinct_mod_maximal' E H lv c T io C V ι hι hunr).2 _ _ fun h => hx (htinj h)
  obtain ⟨gm, g1, g2⟩ := Hyp.gmEx E H lv c T io C V ι hι hc h2 _ _ tau _ hd0 hd2 hconj hfrob hsep
  refine ⟨⟨tau, (N.ordP V.l : ZMod (2 * N.ordP V.l)), gm, n, j₁, j₂, fun _ g s => (Even s.val ↔ g = 0)⟩,
    ⟨htinj, hd0, hd2, hconj, hfrob, hsep,
      fun o => exists_idempotent E H lv c T io C V ι hι hunr _ (tau o) (hfrob o), g1, g2⟩,
    rfl, rfl, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun τ => ?_⟩
  have key : ∀ z', ∃ x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l), tau x.1 x.2 = pl z' ∨
      ComplexEmbedding.conjugate (tau x.1 x.2) = pl z' := by
    intro z'
    obtain ⟨p, hp, -⟩ := hZ z'
    refine ⟨(⟨p.1, hp.1⟩, (p.2.val : ZMod (2 * N.ordP V.l))), ?_⟩
    dsimp only [tau]
    rw [ZMod.val_natCast, tauN_mod]
    unfold tauN
    rw [hp.2]
    by_cases h : Even p.2.val
    · rw [if_pos h]; exact Or.inl rfl
    · rw [if_neg h]; exact Or.inr (conj_conj _)
  have key2 : ∀ σ : E →+* ℂ, (∃ x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l), tau x.1 x.2 = σ) →
      ∃ x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l), tau x.1 x.2 = ComplexEmbedding.conjugate σ := by
    rintro σ ⟨x, rfl⟩
    exact ⟨(x.1, _), (hconj x.1 x.2).symm⟩
  have key3 : ∀ z', ∃ x : {z // z ∈ Z} × ZMod (2 * N.ordP V.l), tau x.1 x.2 = pl z' := by
    intro z'
    obtain ⟨x, h | h⟩ := key z'
    · exact ⟨x, h⟩
    · rw [← h]; exact key2 _ ⟨x, rfl⟩
  by_cases h : InPsi H τ
  · obtain ⟨z', rfl⟩ := (hpsi _).1 h
    exact key3 z'
  · obtain ⟨z', hz'⟩ := (hpsi _).1 ((inPsi_conj_iff τ).2 h)
    have := key2 _ (key3 z')
    rwa [hz', conj_conj] at this
end UpperTheory.G2.RowLab
