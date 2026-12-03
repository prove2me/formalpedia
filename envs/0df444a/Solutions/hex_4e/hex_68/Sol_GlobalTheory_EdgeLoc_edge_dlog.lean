-- Prove2me | solution 1 for GlobalTheory.EdgeLoc.edge_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:36:10.197165+00:00
-- url     : https://prove2.me/submissions/1d290b77-6d72-4b9a-a2c6-af2096dafc4c

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelLStatement
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_f9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometricStatement
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmulStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_EdgeLoc_pow_chain
import Theorems.hex_68.hex_08.Thm_GlobalTheory_EdgeLoc_kum_add
import Theorems.hex_83.hex_84.Thm_GlobalTheory_EdgeLoc_emb_int
import Theorems.hex_cb.hex_a8.Thm_GlobalTheory_EdgeLoc_emb_fix
import Theorems.hex_43.hex_81.Thm_GlobalTheory_EdgeLoc_pint
import Theorems.hex_2a.hex_99.Thm_GlobalTheory_EdgeLoc_ev_int
import Theorems.hex_03.hex_c1.Thm_GlobalTheory_EdgeLoc_ev_fix
import Theorems.hex_c8.hex_89.Thm_GlobalTheory_EdgeLoc_conj_mem
import Theorems.hex_da.hex_3b.Thm_GlobalTheory_EdgeLoc_algZp_root
import Theorems.hex_e7.hex_a4.Thm_GlobalTheory_EdgeLoc_kum_rel
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_7a.hex_79.Thm_GlobalTheory_EdgeAlg_kum_add
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_75.hex_57.Thm_GlobalTheory_K5_Basic_exists_isKum
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_K5_Basic_isInt_gal
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_K5_Basic_mem_gn
import Theorems.hex_70.hex_d8.Thm_GlobalTheory_K5_Basic_qq_ne_zero
import Theorems.hex_92.hex_b9.Thm_GlobalTheory_K5_KummerCup_kum_add
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_K5_KummerCup_qq_ne_zero
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_K5_TopGeo_kum_add
import Theorems.hex_48.hex_a0.Thm_GlobalTheory_K5_TopGeo_qq_ne_zero
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_KumDlog_IsDer_sub
import Theorems.hex_b2.hex_28.Thm_GlobalTheory_T_cup_kummer_dlog_mod_primePow_levelL
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_T_edge_class_cup_product_geometric
import Theorems.hex_8e.hex_bd.Thm_GlobalTheory_T_geometric_level_h1_coboundary
import Theorems.hex_fb.hex_c6.Thm_GlobalTheory_T_kummerCocycle_value_expansion_eq_logDeriv_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.EdgeLoc
namespace GlobalTheory.EdgeLoc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : GlobalTheory.K5.Tower p Ω) (L n : ℕ), n ≤ L → 1 ≤ n → ∀ (ψ : O0 p →+* Ω), IsReb T L ψ → ∀ ι : On p L →ₐ[O0 p] Ω, IsEmb T L ι →
  ∀ (u v : (On p L)ˣ) (α β α' β' : On p L), IsDlog p L (u : On p L) α β → IsDlog p L (v : On p L) α' β' →
  ∀ r s : Ω, r ^ (p ^ n) = ι u → s ^ (p ^ n) = ι v →
  ∀ x y lz η : Gal p Ω → ZMod (p ^ n), IsKum T n (Gn T L) r x → IsKum T n (Gn T L) s y → IsKum T n (Gn T L) (T.ζ (L + n)) lz →
  (∀ g ∈ (Ggeo p Ω ⊓ Gn T L), ∀ h ∈ (Ggeo p Ω ⊓ Gn T L), x g * y h = η h - η (g * h) + η g) →
  (∀ g ∈ (Ggeo p Ω ⊓ Gn T L), ∃ S : Finset Ω, ∀ h ∈ (Ggeo p Ω ⊓ Gn T L), (∀ z ∈ S, h z = g z) → η h = η g) →
  ∃ o : Ω, IsInt p o ∧ (∀ g ∈ (Ggeo p Ω ⊓ Gn T L), g o = o) ∧ ∀ σ ∈ Gn T L, ∀ (θ κ a a' b b' : Ω) (ca cb : ℤ → Ω),
    IsKum T n (Ggeo p Ω ⊓ Gn T L) θ (fun h => η (σ * h * σ⁻¹) - η h - x h * y σ + x σ * y h) →
    κ ≠ 0 → IsAlgZp p κ → θ ^ (p ^ n) * b = κ * a → Ev ψ ca a a' → Ev ψ cb b b' → a ≠ 0 → IsInt p a⁻¹ → b ≠ 0 → IsInt p b⁻¹ →
    Cong p n ((p : Ω) ^ c * (a' / a - b' / b)) (σ⁻¹ o - o - (p : Ω) ^ c * ι (α * β' - β * α') * ((lz σ).val : Ω)) := by
  intro p _ hp2
  obtain ⟨c₁, h53⟩ := GlobalTheory.T.cup_kummer_dlog_mod_primePow_levelL p hp2
  obtain ⟨c₂, hed⟩ := GlobalTheory.T.edge_class_cup_product_geometric p hp2 c₁
  obtain ⟨c₃, hgeo⟩ := GlobalTheory.T.kummerCocycle_value_expansion_eq_logDeriv_smul p hp2
  obtain ⟨c₄, h71⟩ := GlobalTheory.T.geometric_level_h1_coboundary p hp2
  refine ⟨c₂ + c₃ + c₄, ?_⟩
  intro Ω _ _ hΩ T L n hnL hn1 ψ hψ ι hι u v α β α' β' hu hv r s hr hs x y lz η hx hy hlz hcup hloc
  haveI := hΩ.clo
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_pow hpn] at hr; exact (u.isUnit.map ι).ne_zero hr.symm
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_pow hpn] at hs; exact (v.isUnit.map ι).ne_zero hs.symm
  obtain ⟨lq, hlq⟩ := Basic.exists_isKum T n (Gn T L) (Basic.qq_ne_zero T (L + n)) (fun g hg => by
    rw [pow_chain T.qq T.qpow L n, ((Basic.mem_gn T L g).1 hg).2])
  have hcob := h53 Ω hΩ T L n hnL hn1 ι hι u v α β α' β' hu hv r s hr hs x y lz lq hx hy hlz hlq
  have hadd : ∀ g ∈ Gn T L, ∀ h ∈ Gn T L, x (g * h) = x g + x h ∧ y (g * h) = y g + y h :=
    fun g hg h hh => ⟨kum_add T hnL hr0 hx hg hh, kum_add T hnL hs0 hy hg hh⟩
  obtain ⟨o₁, ho₁i, ho₁f, hE⟩ := hed Ω hΩ T L n hnL x y lz lq η (ι (α * β' - β * α')) hadd hlz hlq
    (emb_int L ι _) (fun g hg => emb_fix T hι hg _) hcup hloc hcob
  have hlqΔ : IsKum T n (Ggeo p Ω ⊓ Gn T L) (T.qq (L + n)) lq := fun g hg => hlq g (Subgroup.mem_inf.1 hg).2
  obtain ⟨-, h71k⟩ := h71 Ω hΩ T L n hnL lq hlqΔ
  refine ⟨(p : Ω) ^ (c₃ + c₄) * o₁, (pint _).mul ho₁i, fun g hg => by rw [map_mul, map_pow, map_natCast, ho₁f g hg], ?_⟩
  intro σ hσ θ κ a a' b b' ca cb hθ hκ0 hκ hrel hea heb ha0 hai hb0 hbi
  have hpn0 : 0 < p ^ n := Nat.pos_of_ne_zero hpn
  obtain ⟨ra, hra⟩ := IsAlgClosed.exists_pow_nat_eq a hpn0
  obtain ⟨rb, hrb⟩ := IsAlgClosed.exists_pow_nat_eq b hpn0
  have hra0 : ra ≠ 0 := by rintro rfl; rw [zero_pow hpn] at hra; exact ha0 hra.symm
  have hrb0 : rb ≠ 0 := by rintro rfl; rw [zero_pow hpn] at hrb; exact hb0 hrb.symm
  obtain ⟨ka, hka⟩ := Basic.exists_isKum T n (Ggeo p Ω ⊓ Gn T L) hra0 (fun g hg => by
    rw [hra, (ev_fix hψ hea hg).1])
  obtain ⟨kb, hkb⟩ := Basic.exists_isKum T n (Ggeo p Ω ⊓ Gn T L) hrb0 (fun g hg => by
    rw [hrb, (ev_fix hψ heb hg).1])
  obtain ⟨xa, hxai, hxa⟩ := hgeo Ω hΩ T L n hnL hn1 ψ hψ ca a a' ra hea ha0 hai hra ka lq hka hlqΔ
  obtain ⟨xb, hxbi, hxb⟩ := hgeo Ω hΩ T L n hnL hn1 ψ hψ cb b b' rb heb hb0 hbi hrb kb lq hkb hlqΔ
  have hθ0 : θ ≠ 0 := by
    rintro rfl; rw [zero_pow hpn, zero_mul] at hrel; exact mul_ne_zero hκ0 ha0 hrel.symm
  set ρ : Ω := θ * rb / ra with hρdef
  have hρpow : ρ ^ (p ^ n) = κ := by
    rw [hρdef, div_pow, mul_pow, hra, hrb, hrel, mul_div_assoc, div_self ha0, mul_one]
  have hρalg : IsAlgZp p ρ := algZp_root hκ hpn0 hρpow
  have hρfix : ∀ g ∈ Ggeo p Ω ⊓ Gn T L, g ρ = ρ := fun g hg => (Subgroup.mem_inf.1 hg).1 ρ hρalg
  have hrel' : θ * rb = ρ * ra := by rw [hρdef]; field_simp
  have hK := fun g (hg : g ∈ Ggeo p Ω ⊓ Gn T L) =>
    kum_rel T hθ hka hkb hρfix hrel' (mul_ne_zero hθ0 hrb0) hg
  obtain ⟨we, hwei, hwe⟩ := hE σ hσ
  have hθ0 : θ ≠ 0 := by
    rintro rfl; rw [zero_pow hpn, zero_mul] at hrel; exact mul_ne_zero hκ0 ha0 hrel.symm
  set ρ : Ω := θ * rb / ra with hρdef
  have hρpow : ρ ^ (p ^ n) = κ := by
    rw [hρdef, div_pow, mul_pow, hra, hrb, hrel, mul_div_assoc, div_self ha0, mul_one]
  have hρalg : IsAlgZp p ρ := algZp_root hκ hpn0 hρpow
  have hρfix : ∀ g ∈ Ggeo p Ω ⊓ Gn T L, g ρ = ρ := fun g hg => (Subgroup.mem_inf.1 hg).1 ρ hρalg
  have hrel' : θ * rb = ρ * ra := by rw [hρdef]; field_simp
  have hK := fun g (hg : g ∈ Ggeo p Ω ⊓ Gn T L) =>
    kum_rel T hθ hka hkb hρfix hrel' (mul_ne_zero hθ0 hrb0) hg
  obtain ⟨we, hwei, hwe⟩ := hE σ hσ
  have key : ∀ w, σ⁻¹ (σ w) = w := fun w => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hσo : ∀ g ∈ Ggeo p Ω ⊓ Gn T L, g (σ⁻¹ o₁) = σ⁻¹ o₁ := fun g hg => by
    have h1 := ho₁f _ (conj_mem hσ hg)
    calc g (σ⁻¹ o₁) = σ⁻¹ (σ (g (σ⁻¹ o₁))) := (key _).symm
      _ = σ⁻¹ ((σ * g * σ⁻¹) o₁) := rfl
      _ = σ⁻¹ o₁ := by rw [h1]
  obtain ⟨X, hXd⟩ : ∃ X : Ω, X = (p : Ω) ^ c₃ * (σ⁻¹ o₁ - o₁ - (p : Ω) ^ c₂ * ι (α * β' - β * α') * ((lz σ).val : Ω))
      - (p : Ω) ^ (c₂ + c₃) * (a' / a - b' / b) := ⟨_, rfl⟩
  have hXi : IsInt p X := by
    have ha' := (ev_int hψ hea).2
    have hb' := (ev_int hψ heb).2
    have hfi : IsInt p (ι (α * β' - β * α')) := emb_int L ι _
    have hσi : IsInt p (σ⁻¹ o₁) := Basic.isInt_gal _ ho₁i
    have hlzi : IsInt p (((lz σ).val : Ω)) := by
      have := Basic.isInt_intCast (p := p) (Ω := Ω) ((lz σ).val : ℤ)
      exact_mod_cast this
    rw [hXd, div_eq_mul_inv, div_eq_mul_inv]
    exact ((pint _).mul (((hσi.sub ho₁i).sub (((pint _).mul hfi).mul hlzi)))).sub
      ((pint _).mul ((ha'.mul hai).sub (hb'.mul hbi)))
  have hXf : ∀ g ∈ Ggeo p Ω ⊓ Gn T L, g X = X := fun g hg => by
    have hg2 := (Subgroup.mem_inf.1 hg).2
    rw [hXd]
    simp only [map_sub, map_mul, map_div₀, map_pow, map_natCast, hσo g hg, ho₁f g hg,
      emb_fix T hι hg2, (ev_fix hψ hea hg).1, (ev_fix hψ hea hg).2, (ev_fix hψ heb hg).1, (ev_fix hψ heb hg).2]
  have hXcob : Cob1 n (Ggeo p Ω ⊓ Gn T L) (fun g => X * ((lq g).val : Ω)) := by
    refine ⟨(p : Ω) ^ c₂ * (xa - xb) - (p : Ω) ^ c₃ * we,
      ((pint _).mul (hxai.sub hxbi)).sub ((pint _).mul hwei), fun g hg => ?_⟩
    obtain ⟨z1, hz1, e1⟩ := hwe g hg
    obtain ⟨z2, hz2, e2⟩ := hxa g hg
    obtain ⟨z3, hz3, e3⟩ := hxb g hg
    obtain ⟨z4, hz4, e4⟩ := hK g hg
    refine ⟨(p : Ω) ^ (c₂ + c₃) * z4 + (p : Ω) ^ c₂ * (z2 - z3) - (p : Ω) ^ c₃ * z1,
      (((pint _).mul hz4).add ((pint _).mul (hz2.sub hz3))).sub ((pint _).mul hz1), ?_⟩
    rw [hXd]
    simp only [map_sub, map_mul, map_pow, map_natCast] at e1 e2 e3 e4 ⊢
    linear_combination -(p : Ω) ^ c₃ * e1 + (p : Ω) ^ c₂ * e2 - (p : Ω) ^ c₂ * e3 + (p : Ω) ^ (c₂ + c₃) * e4
  obtain ⟨z, hz, ez⟩ := h71k X hXi hXf hXcob
  refine ⟨-z, hz.neg, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  rw [hXd] at ez
  linear_combination -ez
end GlobalTheory.EdgeLoc
