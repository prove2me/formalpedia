-- Prove2me | solution 1 for GlobalTheory.DieudonneSandwich.sandwichAt_of_covariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:54:33.593177+00:00
-- url     : https://prove2.me/submissions/9628c872-7bf3-42d5-bb23-2dacab9eb382

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_DieudonneSandwich_equivFun_semilinear
import Theorems.hex_11.hex_05.Thm_GlobalTheory_DieudonneSandwich_exists_basis_reduction
import Theorems.hex_64.hex_de.Thm_GlobalTheory_DieudonneSandwich_exists_unit_of_generator
import Theorems.hex_36.hex_17.Thm_GlobalTheory_DieudonneSandwich_reduction_generates
import Theorems.hex_80.hex_06.Thm_GlobalTheory_DieudonneSandwich_exists_dual_basis
import Theorems.hex_c0.hex_1a.Thm_GlobalTheory_DieudonneSandwich_exists_equiv_constDlogT
import Theorems.hex_50.hex_b2.Thm_GlobalTheory_DieudonneSandwich_exists_equiv_muLieGen
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_AinfXi_ainf_local_xi_order
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e9.hex_92.Thm_GlobalTheory_PDivGroup_constHom_comp_charHom
import Theorems.hex_60.hex_b3.Thm_GlobalTheory_PDivGroup_constHom_tateMap
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_PDivGroup_finite_tate
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_PDivGroup_finrank_tate
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_PDivGroup_free_tate
import Theorems.hex_62.hex_08.Thm_GlobalTheory_PDivGroup_lieMap_charHom
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_88.hex_28.Thm_GlobalTheory_PDivGroup_pairing_flip_bijective
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_7b.hex_4f.Thm_GlobalTheory_Sandwich_HodgeTateBound_bound
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.DieudonneSandwich
theorem _root_.solution {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
    {v : Valuation C NNReal} [Algebra O C] (hv : v.Integers O) [IsDomain O] {ε : PreTilt O p}
    (hε : IsPrimitiveSystem ε) (hcov : CovariantDieudonneAt ε) : HodgeTateSandwichAt hε := by
  classical
  have hε1 : IsPrimitiveRoot (root ε).untilt p := by simpa [zeta] using hε 1
  obtain ⟨hdom, -, hker, hsurj, hnu, -, -⟩ := GlobalTheory.AinfXi.ainf_local_xi_order p C v O hv ε hε1
  have hxi : fontaineTheta O p (xi ε) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  haveI : IsIntegrallyClosedIn O C := isIntegrallyClosedIn_iff.2
    ⟨hv.hom_inj, fun hx => hv.exists_of_le_one (hv.isIntegral_iff_v_le_one.1 hx)⟩
  obtain ⟨M, H, ψ, r, ι, π, hadd, hM, hψ, nψ, hr, nr, hex, nι, nπ, -, e₀, e₁, u, he₀, -, hu⟩ := hcov

  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Oˣ, r _ (e₀.symm 1) = (u₁ : O) • ι _ (constDlogT p O) := by
    obtain ⟨e, he⟩ := exists_equiv_constDlogT (p := p) (O := O)
    have hb : Bijective (ι (const p O)) :=
      ⟨(hex _).1, fun y => ((hex _).2.1 y).1 (Subsingleton.elim _ _)⟩
    rw [← he]
    refine exists_unit_of_generator (e ≪≫ₗ LinearEquiv.ofBijective _ hb) _ fun y => ?_
    obtain ⟨m, rfl⟩ := (hr _).1 y
    exact ⟨_, reduction_generates _ e₀ m⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : Oˣ, π _ (r _ (e₁.symm 1)) = (u₂ : O) • muLieGen p O := by
    obtain ⟨e, he⟩ := exists_equiv_muLieGen (p := p) (O := O)
    rw [← he]
    refine exists_unit_of_generator e _ fun y => ?_
    obtain ⟨z, rfl⟩ := (hex _).2.2 y
    obtain ⟨m, rfl⟩ := (hr _).1 z
    exact ⟨_, by rw [reduction_generates _ e₁ m, map_smul]⟩
  refine ⟨u₁, Units.map (padicToO p O : ℤ_[p] →* O) u⁻¹ * u₂⁻¹, fun G Λ _ _ ρ => ?_⟩
  haveI := (hM G).1
  haveI := (hM G).2.1
  haveI := G.finite_tate C
  haveI := G.free_tate C
  let b := Module.finBasisOfFinrankEq (Ainf p O) (M.obj G) (hM G).2.2
  let tb := Module.finBasisOfFinrankEq ℤ_[p] G.Tate (G.finrank_tate C)
  let e := tb.equivFun
  obtain ⟨χ, hχ, hχ'⟩ := exists_dual_basis hε (G.pairing_flip_bijective C) e
  obtain ⟨c, hc⟩ := exists_basis_reduction hsurj hxi (r G) (hr G).1 (fun m => ((hr G).2 m).1) b
  choose n hn using (hψ G).2
  let Φ := tateToM M b (e₀.symm 1)
  have hΦ : ∀ t, Φ t = M.map (constHom G t) (e₀.symm 1) := fun _ => rfl
  let F : Matrix (Fin G.height) (Fin G.height) (Ainf p O) :=
    Matrix.of fun i j => b.repr (Φ (tb j)) i
  have hF : ∀ t, F *ᵥ (ofPadic p O ∘ e t) = b.equivFun (Φ t) := fun t =>
    (equivFun_semilinear Φ tb b t).symm
  let Gm : Matrix (Fin G.height) (Fin G.height) (Ainf p O) :=
    Matrix.of fun i k => ofPadic p O ↑u⁻¹ * e₁ (M.map (charHom G (χ i)) (b k))
  have hG : ∀ m i, (Gm *ᵥ b.equivFun m) i =
      ofPadic p O ↑u⁻¹ * e₁ (M.map (charHom G (χ i)) m) := fun m i => by
    conv_rhs => rw [← b.sum_repr m, map_sum, map_sum, Finset.mul_sum]
    simp only [Gm, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul,
      Module.Basis.equivFun_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  let Ψ : Matrix (Fin G.height) (Fin G.height) (Ainf p O) :=
    Matrix.of fun i k => b.repr (ψ G (b k)) i
  have hΨ : ∀ m, Ψ *ᵥ (phiInv p O ∘ b.equivFun m) = b.equivFun (ψ G m) := fun m =>
    (equivFun_semilinear (ψ G) b b m).symm
  let ρT : Λ →ₐ[ℤ_[p]] Matrix (Fin G.height) (Fin G.height) ℤ_[p] :=
    (LinearMap.toMatrixAlgEquiv tb).toAlgHom.comp (ρ.onTateAlg O)
  have hρT : ∀ a t, ρT a *ᵥ e t = e (tateMap G G O (ρ a) t) := fun a t =>
    LinearMap.toMatrix_mulVec_repr tb tb _ t
  let ρM : Λ →+* Matrix (Fin G.height) (Fin G.height) (Ainf p O) :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.comp ((endMap M G).comp ρ)
  have hρM : ∀ a m, ρM a *ᵥ b.equivFun m = b.equivFun (M.map (ρ a) m) := fun a m =>
    LinearMap.toMatrix_mulVec_repr b b _ m
  have hGF : ∀ t i, (Gm *ᵥ b.equivFun (Φ t)) i = ofPadic p O (e t i) * Sandwich.mu ε := by
    intro t i
    have h1 : M.map (charHom G (χ i)) (Φ t) =
        M.map (e t i • epsHom (zeta ε) hε.zeta_zero (zeta_succ_pow ε)) (e₀.symm 1) := by
      rw [hΦ, ← ModuleCat.comp_apply, ← M.map_comp, constHom_comp_charHom, hχ, map_smul]
      rfl
    have h2 := form_map_smul M e₁.toLinearMap (e₀.symm 1) (e t i)
      (epsHom (zeta ε) hε.zeta_zero (zeta_succ_pow ε))
    have h3 : ofPadic p O ↑u⁻¹ * ofPadic p O u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rw [LinearEquiv.coe_coe, hu (zeta ε) _ _ (fun _ => rfl), LinearEquiv.apply_symm_apply] at h2
    rw [hG, h1, h2]
    linear_combination (ofPadic p O (e t i) * Sandwich.mu ε) * h3
  let D : Datum ε G.height Λ :=
    { F := F, G := Gm, Ψ := Ψ
      Ψ' := Matrix.of fun i k => phiInv p O (b.repr (n (b k)) i)
      ρT := ρT, ρM := ρM
      G_mul_F := by
        ext1 i j
        refine (hGF (tb j) i).trans ?_
        by_cases hij : i = j
        · simp [e, hij]
        · simp [e, hij, Finsupp.single_apply, Ne.symm hij]
      F_eq := by
        ext1 i j
        refine Eq.trans ?_ (congrFun (hΨ (Φ (tb j))) i).symm
        have h0 : ψ _ (e₀.symm 1) = e₀.symm 1 := e₀.injective (by rw [he₀]; simp)
        rw [hΦ, ← nψ, h0]
        rfl
      Ψ_mul := by
        ext1 i j
        refine (congrFun (hΨ (n (b j))) i).trans ?_
        rw [hn]
        simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
      F_act := fun a => by
        ext1 i j
        refine Eq.trans ?_ (congrFun (hρM a (Φ (tb j))) i).symm
        rw [hΦ, ← ModuleCat.comp_apply, ← M.map_comp, ← constHom_tateMap, ← hΦ, ← hF, ← hρT]
        simp [e, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply] }
  have red : ∀ (X : Matrix (Fin G.height) (Fin G.height) (Ainf p O)) (y : Fin G.height → Ainf p O),
      Matrix.toLin' (X.map (fontaineTheta O p)) (fontaineTheta O p ∘ y) =
        fontaineTheta O p ∘ (X *ᵥ y) := fun X y =>
    funext fun i => (RingHom.map_mulVec _ X y i).symm
  have hal : ∀ t, D.al (toO e t) = (u₁ : O) • c.equivFun (ι G (hodgeTate G t)) := fun t => by
    refine (red F (ofPadic p O ∘ e t)).trans ?_
    rw [hF, ← hc, hΦ, ← nr, hu₁, map_smul, map_smul, nι, hodgeTate_eq_omegaDualMap]
  have hact : ∀ a y, actH D a (c.equivFun y) = c.equivFun (H.map (ρ a) y) := fun a y => by
    obtain ⟨m, rfl⟩ := (hr G).1 y
    rw [nr, hc, hc, ← hρM]
    exact red _ _
  have hbb : ∀ y i, D.bb (c.equivFun y) i =
      padicToO p O ↑u⁻¹ * ↑u₂⁻¹ * π G y (dlog G (χ i)) := fun y i => by
    obtain ⟨m, rfl⟩ := (hr G).1 y
    have h1 := nπ _ _ (charHom G (χ i)) (r G m)
    rw [nr, reduction_generates _ e₁, map_smul, hu₂, lieMap_charHom] at h1
    have h2 := LinearMap.congr_fun h1 (dlogT p O)
    simp only [LinearMap.smul_apply, muLieGen_dlogT, smul_eq_mul, mul_one] at h2
    rw [hc]
    refine (congrFun (red Gm _) i).trans ?_
    rw [Function.comp_apply, hG, map_mul, ← h2, mul_assoc, mul_comm _ (u₂ : O),
      Units.inv_mul_cancel_left]
    rfl

  have hFil : ∀ y, c.equivFun y ∈ D.Fil ↔ π G y = 0 := fun y => by
    refine ⟨fun hy => ?_, fun hy => funext fun i => by rw [hbb, hy]; simp⟩
    have hr' : ∀ x, π G (c.equivFun.symm (D.al x)) = 0 := fun x => by
      have hx : x = ∑ j, x j • toO e (tb j) := by
        funext i
        simp [toO, e, Finset.sum_apply, Finsupp.single_apply, apply_ite (padicToO p O)]
      rw [hx, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, hal, map_smul, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply,
        (hex G).2.1.apply_apply_eq_zero, smul_zero, smul_zero]
    obtain ⟨x, hx⟩ := (GlobalTheory.Sandwich.HodgeTateBound.bound p C v O hv ε hε1 Λ _ D).2.2.2.1 _ hy
    have h1 := hr' x
    rw [hx, map_smul, LinearEquiv.symm_apply_apply, map_smul] at h1
    exact LinearMap.ext fun w =>
      (mul_eq_zero.1 (LinearMap.congr_fun h1 w)).resolve_left hnu
  let fil₀ : G.dual.omega →ₗ[O] D.Fil := (c.equivFun.toLinearMap ∘ₗ ι G).codRestrict _ fun w =>
    (hFil _).2 ((hex G).2.1.apply_apply_eq_zero w)
  have hfil : Bijective fil₀ := by
    refine ⟨fun w w' h => (hex G).1 (c.equivFun.injective (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := c.equivFun.surjective x
    obtain ⟨w, rfl⟩ := ((hex G).2.1 y).1 ((hFil y).1 hx)
    exact ⟨w, rfl⟩
  have hk : D.Fil = LinearMap.ker (π G ∘ₗ c.equivFun.symm.toLinearMap) := by
    ext x
    obtain ⟨y, rfl⟩ := c.equivFun.surjective x
    rw [hFil, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  let lie := Submodule.quotEquivOfEq _ _ hk ≪≫ₗ LinearMap.quotKerEquivOfSurjective
    (π G ∘ₗ c.equivFun.symm.toLinearMap) ((hex G).2.2.comp c.equivFun.symm.surjective)
  have hlie : ∀ y, lie (D.Fil.mkQ (c.equivFun y)) = π G y := fun y =>
    congrArg (π G) (c.equivFun.symm_apply_apply y)
  refine ⟨D, e, LinearEquiv.ofBijective fil₀ hfil, lie, fun a t => (hρT a t).symm,
    fun a w => ?_, fun a m => ?_, fun t => ?_, fun x χ' => ?_⟩
  · exact (congrArg c.equivFun (nι _ _ (ρ a) w).symm).trans (hact a _).symm
  · obtain ⟨y, rfl⟩ := c.equivFun.surjective m
    rw [hact, hlie, hlie]
    exact nπ _ _ (ρ a) y
  · rw [hal, hodgeTate_eq_omegaMap]
    rfl
  · obtain ⟨y, rfl⟩ := (hex G).2.2 x
    rw [← dlog_eq_omegaMap]
    conv_lhs => rw [← hlie, LinearEquiv.symm_apply_apply]
    conv_rhs => rw [hχ' χ', map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dlog_smul (padicToO p O), map_smul, smul_eq_mul]
    have : bQuot D (D.Fil.mkQ (c.equivFun y)) i = _ := hbb y i
    rw [this]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe]
    ring
end GlobalTheory.DieudonneSandwich
