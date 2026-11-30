-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.fix_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:53:06.942287+00:00
-- url     : https://prove2.me/submissions/d531dc81-9a71-4960-90a2-250aca5a6182

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
import Theorems.hex_4a.hex_ac.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_apply
import Theorems.hex_ef.hex_82.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_surj
import Theorems.hex_e2.hex_5b.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_inj
import Theorems.hex_63.hex_98.Thm_UpperTheory_V_Z_Sym_Loc_CP_herm_mkL
import Theorems.hex_65.hex_9c.Thm_UpperTheory_V_Z_Sym_Loc_CP_semi_mkL
import Theorems.hex_d2.hex_b9.Thm_UpperTheory_V_Z_Sym_Loc_CP_poly_mem
import Theorems.hex_19.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_CP_poly_Mu
import Theorems.hex_32.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_CP_Mu_Mu
import Theorems.hex_d3.hex_67.Thm_UpperTheory_V_Z_Sym_Loc_descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {c t σ : K} {ε : Oˣ} {r : O}
private theorem mkL_mu_half_one_add_omega_eq {R : K} (h1 : R ≠ 0) (h2 : 2 + R ≠ 0) (hr : R ^ 2 = 2 + τ) (v w : K × Etau K τ) :
    mkL Δ σ (Mu (R⁻¹ • (1 + ω)) v, Mu (R⁻¹ • (1 + ω)) w) =
      R⁻¹ • (mkL Δ σ (v, w) + mkL Δ σ (Mu ω v, Mu ω w)) -
        (R * (2 + R))⁻¹ • (mkL Δ σ (Mu ω (Mu ω v), Mu ω (Mu ω w)) - (R ^ 2 - 2) • mkL Δ σ (Mu ω v, Mu ω w) +
          mkL Δ σ (v, w)) := by
  rw [poly_Mu h1 h2 hr (Or.inl rfl) v, poly_Mu h1 h2 hr (Or.inl rfl) w]
  ext <;> simp [mkL_apply] <;> ring
private theorem sq_inv_smul_one_add_omega_eq_omega {R : K} (h1 : R ≠ 0) (hr : R ^ 2 = 2 + τ) :
    (R⁻¹ • (1 + ω) : Etau K τ) * (R⁻¹ • (1 + ω)) = ω := by
  ext <;> simp <;> field_simp <;>
    first | ring1 | linear_combination hr | linear_combination -hr | linear_combination 2 * hr | linear_combination -2 * hr
private theorem isInt_herm_mkL_iff_bf_integral (L : IsLoc O Δ) (hσ : Δ * σ ^ 2 = algebraMap O K ε) (hσ0 : σ ≠ 0)
    (v w v' w' : K × Etau K τ) :
    IsInt O (herm c (t • (1 : EL Δ τ)) (mkL Δ σ (v', w')) (mkL Δ σ (v, w))) ↔
      (Bf τ c t v' v - algebraMap O K ε * Bf τ c t w' w ∈ (algebraMap O K).range ∧
        Bf τ c t w' v - Bf τ c t v' w ∈ (algebraMap O K).range) := by
  rw [herm_mkL, (descent O K Δ L σ ε hσ _).1, hσ]
  exact and_congr Iff.rfl
    ⟨fun ⟨b, hb⟩ => ⟨b, ((mul_right_inj' hσ0).1 hb).symm⟩, fun ⟨b, hb⟩ => ⟨b, by rw [← hb]⟩⟩
end UpperTheory.V.Z.Sym.Loc.CP
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {c t σ : K} {ε : Oˣ} {r : O}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hσ : Δ * σ ^ 2 = algebraMap O K ε) (h1 : IsUnit r) (h2 : IsUnit (2 + r)) (hr : algebraMap O K r ^ 2 = 2 + τ)
    {T : Set (Sp Δ τ)} (hT : IsFix O c (ofE Δ ((algebraMap O K r)⁻¹ • (1 + ω))) (t • (1 : EL Δ τ)) T) :
    ∃ S, Uni O c t S ∧ Mu ω '' S = S ∧ T = up Δ σ S := by
  obtain ⟨t0, ht0⟩ := hT.fg
  subst ht0
  obtain ⟨U, hU⟩ : ∃ U : Etau K τ, U = (algebraMap O K r)⁻¹ • (1 + ω) := ⟨_, rfl⟩
  rw [← hU] at hT
  set M := Submodule.span O (t0 : Set (Sp Δ τ)) with hMdef
  have hε : algebraMap O K ε ≠ 0 := (ε.isUnit.map (algebraMap O K)).ne_zero
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hε (by rw [← hσ]; ring)
  have hR1 : algebraMap O K r ≠ 0 := (h1.map (algebraMap O K)).ne_zero
  have hR2 : 2 + algebraMap O K r ≠ 0 := by
    have := (h2.map (algebraMap O K)).ne_zero
    rwa [map_add, map_ofNat] at this
  have hUU : U * U = ω := by
    rw [hU]
    exact sq_inv_smul_one_add_omega_eq_omega hR1 hr
  have hneg : ∀ (a : Etau K τ) (x : K × Etau K τ), Mu a (-x) = -Mu a x := by
    intro a x
    ext <;> simp [Mu]
  have hMu0 : ∀ a : Etau K τ, Mu a 0 = 0 := by
    intro a
    ext <;> simp [Mu]
  have hstab := hT.stab
  have hφ : ∀ x ∈ M, semi (ofE Δ U) x ∈ M := by
    intro x hx
    have : semi (ofE Δ U) x ∈ semi (ofE Δ U) '' (M : Set (Sp Δ τ)) := ⟨x, hx, rfl⟩
    rwa [hstab] at this
  have hφ' : ∀ y ∈ M, ∃ x ∈ M, semi (ofE Δ U) x = y := by
    intro y hy
    have : y ∈ (M : Set (Sp Δ τ)) := hy
    rw [← hstab] at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx, e⟩
  have hss : ∀ a b, semi (ofE Δ U) (semi (ofE Δ U) (mkL Δ σ (a, b))) = mkL Δ σ (Mu ω a, Mu ω b) := by
    intro a b
    rw [semi_mkL, semi_mkL, hneg, neg_neg, Mu_Mu, Mu_Mu, hUU]
  have hA : ∀ v w, mkL Δ σ (v, w) ∈ M → mkL Δ σ (Mu U v, Mu U w) ∈ M := by
    intro v w h
    have key := poly_mem (K := K) M (fun x => semi (ofE Δ U) (semi (ofE Δ U) x))
      (fun x hx => hφ _ (hφ x hx)) h1 h2 h
    simp only [hss] at key
    rw [hU, mkL_mu_half_one_add_omega_eq hR1 hR2 hr]
    exact key
  obtain ⟨h2u, hh⟩ := L.two
  have hK : algebraMap O K ↑h2u⁻¹ * 2 = 1 := by
    have : algebraMap O K (↑h2u⁻¹ * ↑h2u) = 1 := by simp
    rwa [map_mul, hh, map_ofNat] at this
  have hsplit : ∀ v w, mkL Δ σ (v, w) ∈ M → mkL Δ σ (v, 0) ∈ M ∧ mkL Δ σ (0, w) ∈ M := by
    intro v w h
    obtain ⟨x, hx, hxe⟩ := hφ' _ h
    obtain ⟨a, b, rfl⟩ := mkL_surj hσ0 x
    rw [semi_mkL] at hxe
    obtain ⟨rfl, rfl⟩ := mkL_inj hσ0 hxe
    have hAx := hA a b hx
    have hφx := hφ _ hx
    rw [semi_mkL] at hφx
    constructor
    · have e : ((Mu U a, 0) : (K × Etau K τ) × (K × Etau K τ)) =
          algebraMap O K ↑h2u⁻¹ • ((Mu U a, Mu U b) + (Mu U a, -Mu U b)) := by
        rw [Prod.mk_add_mk, add_neg_cancel, ← two_smul K (Mu U a), Prod.smul_mk, smul_smul, hK, one_smul,
          smul_zero]
      rw [e, map_smul, map_add, algebraMap_smul]
      exact M.smul_mem _ (M.add_mem hAx hφx)
    · have e : ((0, -Mu U b) : (K × Etau K τ) × (K × Etau K τ)) =
          algebraMap O K ↑h2u⁻¹ • ((Mu U a, -Mu U b) - (Mu U a, Mu U b)) := by
        rw [Prod.mk_sub_mk, sub_self, ← neg_add', ← two_smul K (Mu U b), Prod.smul_mk, smul_zero, smul_neg,
          smul_smul, hK, one_smul]
      rw [e, map_smul, map_sub, algebraMap_smul]
      exact M.smul_mem _ (M.sub_mem hφx hAx)
  have hswap1 : ∀ w, mkL Δ σ (0, w) ∈ M → mkL Δ σ (w, 0) ∈ M := by
    intro w hw
    show mkL Δ σ (w, 0) ∈ (M : Set (Sp Δ τ))
    refine (hT.dual _).2 fun x hx => ?_
    obtain ⟨v', w', rfl⟩ := mkL_surj hσ0 x
    obtain ⟨hv'0, h0w'⟩ := hsplit v' w' hx
    have k1 := (hT.dual (mkL Δ σ (0, w))).1 hw (mkL Δ σ (v', 0)) hv'0
    have k2 := (hT.dual (mkL Δ σ (0, w))).1 hw (mkL Δ σ (0, w')) h0w'
    rw [isInt_herm_mkL_iff_bf_integral L hσ hσ0] at k1 k2 ⊢
    simp only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero, zero_sub] at k1 k2 ⊢
    refine ⟨by simpa using (algebraMap O K).range.neg_mem k1.2, ?_⟩
    obtain ⟨a, ha⟩ := k2.1
    refine ⟨-(↑ε⁻¹ * a), ?_⟩
    rw [map_neg, map_mul, map_units_inv, ha]
    field_simp
  have hswap2 : ∀ v, mkL Δ σ (v, 0) ∈ M → mkL Δ σ (0, v) ∈ M := by
    intro v hv
    show mkL Δ σ (0, v) ∈ (M : Set (Sp Δ τ))
    refine (hT.dual _).2 fun x hx => ?_
    obtain ⟨v', w', rfl⟩ := mkL_surj hσ0 x
    obtain ⟨hv'0, h0w'⟩ := hsplit v' w' hx
    have k1 := (hT.dual (mkL Δ σ (v, 0))).1 hv (mkL Δ σ (v', 0)) hv'0
    have k2 := (hT.dual (mkL Δ σ (v, 0))).1 hv (mkL Δ σ (w', 0)) (hswap1 w' h0w')
    rw [isInt_herm_mkL_iff_bf_integral L hσ hσ0] at k1 k2 ⊢
    simp only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero, zero_sub] at k1 k2 ⊢
    exact ⟨(algebraMap O K).range.neg_mem ((algebraMap O K).range.mul_mem ⟨↑ε, rfl⟩ k2.1),
      (algebraMap O K).range.neg_mem k1.1⟩
  refine ⟨{v | mkL Δ σ (v, 0) ∈ M}, ⟨?_, ?_⟩, ?_, ?_⟩
  · have inj : Function.Injective (mkL (τ := τ) Δ σ) := fun p q h => Prod.ext_iff.2 (mkL_inj hσ0 h)
    have surj : Function.Surjective (mkL (τ := τ) Δ σ) := fun x => by
      obtain ⟨v, w, h⟩ := mkL_surj hσ0 x
      exact ⟨(v, w), h.symm⟩
    let e := LinearEquiv.ofBijective (mkL (τ := τ) Δ σ) ⟨inj, surj⟩
    have he : ∀ a b, e.symm (mkL Δ σ (a, b)) = (a, b) := fun a b => e.symm_apply_apply (a, b)
    let p := ((LinearMap.fst K (K × Etau K τ) (K × Etau K τ)).comp e.symm.toLinearMap).restrictScalars O
    have hp : ∀ a b, p (mkL Δ σ (a, b)) = a := by
      intro a b
      simp [p, he]
    obtain ⟨s, hs⟩ := Submodule.FG.map p (⟨t0, rfl⟩ : M.FG)
    refine ⟨s, ?_⟩
    rw [hs]
    ext v
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · intro hv
      exact ⟨_, hv, hp v 0⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, b, rfl⟩ := mkL_surj hσ0 x
      rw [hp]
      exact (hsplit a b hx).1
  · intro y
    constructor
    · intro hy x hx
      have k := (hT.dual (mkL Δ σ (y, 0))).1 hy (mkL Δ σ (x, 0)) hx
      rw [isInt_herm_mkL_iff_bf_integral L hσ hσ0] at k
      simp only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero] at k
      exact k.1
    · intro h
      show mkL Δ σ (y, 0) ∈ (M : Set (Sp Δ τ))
      refine (hT.dual _).2 fun x hx => ?_
      obtain ⟨v', w', rfl⟩ := mkL_surj hσ0 x
      obtain ⟨hv'0, h0w'⟩ := hsplit v' w' hx
      rw [isInt_herm_mkL_iff_bf_integral L hσ hσ0]
      simp only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero]
      exact ⟨h v' hv'0, h w' (hswap1 w' h0w')⟩
  · ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      have key := hφ _ (hφ (mkL Δ σ (a, 0)) ha)
      rw [hss, hMu0] at key
      exact key
    · intro hv
      obtain ⟨x1, hx1, e1⟩ := hφ' (mkL Δ σ (v, 0)) hv
      obtain ⟨x0, hx0, e0⟩ := hφ' _ hx1
      obtain ⟨a, b, rfl⟩ := mkL_surj hσ0 x0
      rw [← e0, hss] at e1
      exact ⟨a, (hsplit a b hx0).1, (mkL_inj hσ0 e1).1⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨v, w, rfl⟩ := mkL_surj hσ0 x
      obtain ⟨h1', h2'⟩ := hsplit v w hx
      exact ⟨v, h1', w, hswap1 w h2', rfl⟩
    · rintro ⟨v, hv, w, hw, rfl⟩
      have hv' : mkL Δ σ (v, 0) ∈ M := hv
      have hw' : mkL Δ σ (w, 0) ∈ M := hw
      have key := M.add_mem hv' (hswap2 w hw')
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] at key
      exact key
end UpperTheory.V.Z.Sym.Loc.CP
