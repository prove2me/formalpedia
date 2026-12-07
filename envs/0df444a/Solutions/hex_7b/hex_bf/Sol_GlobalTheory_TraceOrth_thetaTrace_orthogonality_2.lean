-- Prove2me | solution 2 for GlobalTheory.TraceOrth.thetaTrace_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:00.464229+00:00
-- url     : https://prove2.me/submissions/079cd351-2c14-4836-be9b-a0a94c0ee437

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_30.hex_08.Thm_GlobalTheory_TraceOrth_gs_cf
import Theorems.hex_76.hex_3f.Thm_GlobalTheory_TraceOrth_pt_inj
import Theorems.hex_92.hex_b4.Thm_GlobalTheory_TraceOrth_pt_mulT
import Theorems.hex_a0.hex_c4.Thm_GlobalTheory_TraceOrth_IsHomT_pointed
import Theorems.hex_bc.hex_6c.Thm_GlobalTheory_TraceOrth_IsHomT_neg
import Theorems.hex_36.hex_72.Thm_GlobalTheory_TraceOrth_isHomT_mulT
import Theorems.hex_26.hex_30.Thm_GlobalTheory_TraceOrth_IsHomT_comp
import Theorems.hex_b5.hex_e0.Thm_GlobalTheory_TraceOrth_IsHomT_transl
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_TraceOrth_IsHomT_mem_ker
import Theorems.hex_ac.hex_2d.Thm_GlobalTheory_TraceOrth_isHomT_conj
import Theorems.hex_7b.hex_35.Thm_GlobalTheory_TraceOrth_conj_comp
import Theorems.hex_e3.hex_9b.Thm_GlobalTheory_TraceOrth_conj_pow
import Theorems.hex_c7.hex_bd.Thm_GlobalTheory_TraceOrth_cf_comp
import Theorems.hex_f1.hex_89.Thm_GlobalTheory_TraceOrth_exists_rigIso_dual
import Theorems.hex_cf.hex_5c.Thm_GlobalTheory_TraceOrth_sum_val
import Theorems.hex_dc.hex_a5.Thm_GlobalTheory_TraceOrth_finite_tors
import Theorems.hex_2e.hex_40.Thm_GlobalTheory_TraceOrth_exists_not_weilIs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_33.Thm_GlobalTheory_AbLaw_FromCube_symLift
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_0c.hex_96.Thm_GlobalTheory_ThetaTrace_IsDescLift_symLift
import Theorems.hex_48.hex_e6.Thm_GlobalTheory_ThetaTrace_IsMulPull_exists_isRigIso
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ThetaTrace_exists_isActOf
import Theorems.hex_64.hex_e6.Thm_GlobalTheory_ThetaTrace_exists_isDescLift
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_ThetaTrace_isCarried_of_val
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_bc.hex_06.Thm_GlobalTheory_ThetaTrace_sv_sum
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
namespace GlobalTheory.TraceOrth
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (K : Type) [Field K] (x x' : Sp K ⟶ Xo.X) (f : Fib Xo x ⟶ Fib Xo x') (f' : Fib Xo x' ⟶ Fib Xo x) (p : ℕ) (s : LB.Sec (PPx x)) (s₀ s' : LB.Sec (PPx x')) (a : K), p.Prime → IsPair (p ^ 2) f f' → AllRat Xo x' (p ^ 3) → a ≠ 0 → (∀ i, s'.f i = scal x' a i * s₀.f i) → IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj x x' f.left) p s s' → ∃ (b ζ : K) (m : ℕ), ζ ^ p = 1 ∧ a * b = (p : K) ^ m * ζ ∧ ∃ f₂ : Fib Xo x' ⟶ Fib Xo x, IsMonHom f₂ ∧ f ≫ f₂ = 𝟙 _ ^ (p ^ 3) ∧ ∃ t, IsPullOf (p ^ 2) f₂ b s t ∧ IsTranslSum (p ^ 2) s₀ t := by
  intro E _ _ _ H Dw l Xo K _ x x' f f' p s s₀ s' a hp ⟨hf, hf', c₁, c₂, _, _⟩ hR ha hs htr
  have hA : IsAbelianScheme Xo.univ.t.G := (UnivPol.pol Xo).isAb
  have : Fact p.Prime := ⟨hp⟩
  have : IsCommMonObj (Fib Xo x) := Functor.isCommMonObj_obj
  let iso := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Sp K, ⊤) := iso.toMulEquiv.isDomain
  have hΨ := isHomT_conj f
  have hΨ' := isHomT_conj f'
  have k₁ : conj x x' f.left ≫ conj x' x f'.left = (mulT Xo.univ.t.G (Over.mk x) (p ^ 2)).left := by
    rw [← conj_comp, c₁, conj_pow]
  have k₂ : conj x' x f'.left ≫ conj x x' f.left = (mulT Xo.univ.t.G (Over.mk x') (p ^ 2)).left := by
    rw [← conj_comp, c₂, conj_pow]
  have k₃ : conj x' x (f' ≫ 𝟙 (Fib Xo x) ^ p).left =
      conj x' x f'.left ≫ (mulT Xo.univ.t.G (Over.mk x) p).left := by rw [conj_comp, conj_pow]
  generalize conj x x' f.left = Ψ at *
  generalize conj x' x f'.left = Ψ' at *
  have hΨ₂ := hΨ'.comp (isHomT_mulT p)
  obtain ⟨β, s₁, n, c, hβ, hs₁, hr, hv⟩ := isThetaTrace_iff.1 htr
  obtain ⟨β₀, hβ₀, hc₀⟩ := hs₁.exists_isRigIso
  obtain ⟨s₄, hs₄⟩ := exists_isMulPull (p ^ 2) s₀
  obtain ⟨β₄, hβ₄, hc₄⟩ := hs₄.exists_isRigIso
  obtain ⟨β₂, hβ₂, h₂⟩ := exists_rigIso_dual hΨ'.pointed k₂ hβ hβ₀ hβ₄
  obtain ⟨φ, hφ⟩ := hΨ _ x x' (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨φ', hφ'⟩ := hΨ' _ x' x (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  have e₁ : ∀ u, φ' (φ u) = u ^ p ^ 2 := fun u => pt_inj (𝟙 _) (Category.id_comp x) (by
    rw [← hφ', ← hφ, Category.assoc, k₁, pt_mulT])
  have e₂ : ∀ u, φ (φ' u) = u ^ p ^ 2 := fun u => pt_inj (𝟙 _) (Category.id_comp x') (by
    rw [← hφ, ← hφ', Category.assoc, k₂, pt_mulT])
  let D : Subgroup (Over.mk x' ⟶ Xo.univ.t.G) := ((powMonoidHom p).comp φ').ker
  have hD : ∀ d : D, φ' d ^ p = 1 := fun d => d.2
  have hD3 : ∀ d : D, d.1 ^ p ^ 3 = 1 := fun d => by
    rw [pow_succ p 2, pow_mul, ← e₂, ← map_pow, hD, map_one]
  have hD4 : ∀ d : D, d.1 ^ (p ^ 2) ^ 2 = 1 := fun d => by
    rw [show (p ^ 2) ^ 2 = p ^ 3 * p by ring, pow_mul, hD3, one_pow]
  have := finite_tors x' (pow_pos hp.pos 3)
  have : Finite D := Finite.of_injective
    (fun d : D => (⟨d.1, hD3 d⟩ : {w : Over.mk x' ⟶ Xo.univ.t.G // w ^ p ^ 3 = 1}))
    fun a b h => Subtype.ext (congrArg (·.1) h)
  let _ := Fintype.ofFinite D
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := D)).1 fun d => ⟨3, Subtype.ext (hD3 d)⟩
  rw [Nat.card_eq_fintype_card] at hm
  have hK : ∀ d : D, d.1 ∈ transKer _ (Ψ' ≫ (mulT Xo.univ.t.G (Over.mk x) p).left) := fun d =>
    hΨ₂.mem_ker.2 (by rw [← Category.assoc, hφ', pt_mulT, hD])
  choose U hU hU' using fun d : D => exists_isDescLift hβ₂.2.1 (hK d)
  choose F hF using fun d : D => exists_isActOf (U d) s₄
  obtain ⟨ζ, hζ, hval⟩ := sum_val hA hΨ.pointed hΨ'.pointed k₂ hβ.2.1 hβ₀.2.1 h₂ (φ'.comp D.subtype) hD U hU'
    (fun d => by rw [hU]; exact hΨ'.transl (hφ' d)) hr (fun i hi => by
      have h0 : φ (c i) = 1 := pt_inj _ _ ((hφ _).symm.trans (hΨ.mem_ker.1 (hr.1 i)))
      obtain ⟨d, e, hde, he, hw⟩ := exists_not_weilIs hΨ hΨ' hp k₁ hR (by rw [← e₁, h0, map_one]) hi
      obtain rfl : φ' d = e := pt_inj _ _ ((hφ' d).symm.trans hde)
      exact ⟨⟨d, he⟩, hw⟩) hc₀ hc₄ (a := toΓ K a) hs hv F hF
  have hi : ∀ u, toΓ K (iso u) = u := fun u => iso.symm_apply_apply u
  refine ⟨a⁻¹ * (p ^ m * iso ζ.val), iso ζ.val, m, ?_, mul_inv_cancel_left₀ ha _, f' ≫ 𝟙 (Fib Xo x) ^ p, ?_, ?_, ?_⟩
  · rw [← map_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one, map_one]
  · have hpow : ∀ j : ℕ, IsMonHom (𝟙 (Fib Xo x) ^ j) := fun j => by
      induction j with
      | zero => rw [pow_zero]; exact inferInstanceAs (IsMonHom (toUnit _ ≫ η[Fib Xo x]))
      | succ j ih =>
        rw [pow_succ]
        exact inferInstanceAs (IsMonHom (lift (𝟙 (Fib Xo x) ^ j) (𝟙 _) ≫ μ[Fib Xo x]))
    have := hpow p
    infer_instance
  · rw [← Category.assoc, c₁, MonObj.comp_pow, Category.comp_id, ← pow_mul, ← pow_succ]
  let ε := (Fintype.equivFin D).symm
  let t : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (((p ^ 2 : ℕ) : ℤ) ^ 2) (Over.mk x')) :=
    SecM.toSec _ (∑ i, SecM.ofSec _ (F (ε i)))
  have ht : ∀ j, t.f j = ∑ i, (F (ε i)).f j := fun j => by
    show (∑ i, SecM.ofSec _ (F (ε i)) : SecM Xo.univ.t.G Xo.univ.t.PP.L _ (Over.mk x')).1 j = _
    rw [Submodule.coe_sum, Finset.sum_apply]; rfl
  refine ⟨t, ?_, _, fun i => F (ε i), fun i => ?_, ht⟩
  · let s'' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 (Over.mk x)) :=
      SecM.toSec _ ((show Γ((Over.mk x).left, ⊤) from toΓ K (a⁻¹ * (p ^ m * iso ζ.val))) • SecM.ofSec _ s)
    have h'' : ∀ j, s''.f j = liftFun Xo.univ.t.G (T := Over.mk x) _ (toΓ K (a⁻¹ * (p ^ m * iso ζ.val))) * s.f j :=
      fun _ => rfl
    rw [IsPullOf, k₃]
    refine ⟨β₂, s'', hβ₂, h'', isCarried_of_val fun z J hJ => ?_⟩
    have h := hval _ (𝟙 _) z J hJ
    rw [sv_sum ht _ z hJ, ε.sum_comp (fun d => sv _ _ (F d) (𝟙 _) z J), sv_smul (T := Over.mk x) h'' _ z hJ,
      gs_cf, cf_comp hΨ₂.pointed.1, map_mul, map_mul, _root_.mul_assoc, _root_.mul_assoc, map_mul, hi, map_pow,
      map_natCast, ← Nat.cast_pow p m, ← hm, ← _root_.mul_assoc, ← _root_.mul_assoc, _root_.mul_assoc _ (sv _ _ s _ z J), _root_.mul_assoc, ← h, ← _root_.mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ ha,
      map_one, map_one, _root_.one_mul]
  · obtain ⟨α₀, α, a₁, a₂, a₃, a₄⟩ := hs₄
    have h4 : (U (ε i)).pt ^ (p ^ 2) ^ 2 = 1 := by rw [hU]; exact hD4 _
    exact ⟨_, (U (ε i)).pt, α₀, α, s₄, U (ε i), rfl, h4, a₁, a₂, a₃, a₄,
      (hU' _).symLift hβ₂.2.1 Xo.univ.t.sym hΨ₂.neg h4, hF _⟩
end GlobalTheory.TraceOrth
