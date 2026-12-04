-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LieTwist.LL_equiv_lie_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:16.666272+00:00
-- url     : https://prove2.me/submissions/a5360a4c-20ee-45ee-9a0a-33f673f209c6

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Theorems.hex_d0.hex_c0.Thm_GlobalTheory_PerfdLat_LieTwist_mem_ker_smul_top
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_PerfdLat_LieTwist_exists_addEquiv
import Theorems.hex_b4.hex_d3.Thm_P2M_GlobalTheory_PerfdLat_LieTwist_red_of___eq_379d564ea4a8
import Theorems.hex_16.hex_8d.Thm_GlobalTheory_PerfdLat_LieTwist_mem_H_iff
import Theorems.hex_6a.hex_9d.Thm_GlobalTheory_PerfdLat_LieTwist_theta_xiN_smul_mem
import Theorems.hex_be.hex_85.Thm_GlobalTheory_PerfdLat_CycElem_theta_xiN_mul
import Theorems.hex_d5.hex_7f.Thm_GlobalTheory_PerfdLat_PrismData_mem_Fil
import Theorems.hex_87.hex_26.Thm_GlobalTheory_PerfdLat_PrismData_toLie_surjective
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one
import Theorems.hex_d3.hex_d1.Thm_GlobalTheory_PerfdLat_thetaPhiInv_mu
import Theorems.hex_a6.hex_7b.Thm_GlobalTheory_PerfdLat_zeta_sub_one_dvd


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
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.LieTwist
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G), ∀ n,
    (∀ x ∈ H D c n, fontaineTheta S.R p (xiN S (n + 1)) • x ∈ H D c (n + 1)) ∧
    ∃ lam : G.Lie →+ LL D c n,
      (∀ (m : D.Cov G) (x : H D c n), (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _
          (fun j => (phiInv p S.R)^[n + 1] (coord D c m j)) = (zeta S.ε (n + 1) - 1) • (x : Fin G.height → S.R) →
        lam (D.toLie G m) = Submodule.Quotient.mk x) ∧
      ∀ s : S.R →+* S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))},
        (∀ a : Ainf p S.R, s (fontaineTheta S.R p a) =
          Ideal.Quotient.mk _ (fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a))) →
        ∃ e : (ModuleCat.extendScalars s).obj (ModuleCat.of S.R G.Lie) ≃+ LL D c n, ∀ (r : S.R) (y : G.Lie),
          e ((Ideal.Quotient.mk _ r : S.R ⧸ Ideal.span {fontaineTheta S.R p (xiN S (n + 1))}) ⊗ₜ[S.R, s] y) =
            r • lam y := by
  intro p _ D S G c n
  refine ⟨theta_xiN_smul_mem D c n, ?_⟩
  obtain ⟨v, hv⟩ := zeta_sub_one_dvd S n
  have hr : IsSMulRegular S.R v := IsSMulRegular.of_mul (a := zeta S.ε (n + 1) - 1) (hv ▸ isSMulRegular_zeta_sub_one S 0)
  have hv' : zeta S.ε 1 - 1 = (zeta S.ε (n + 1 + 1) - 1) * (v * fontaineTheta S.R p (xiN S (n + 1))) := by
    rw [hv, ← CycElem.theta_xiN_mul S (n + 1)]; ring
  let x : D.Cov G →ₛₗ[thetaPhiInv S (n + 1)] H D c n :=
    ((LinearMap.lsmul S.R _ v).comp (red D c (n + 1))).codRestrict _ fun m => (mem_H_iff D c n hv _).2 ⟨m, rfl⟩
  let π : D.Cov G →ₛₗ[thetaPhiInv S (n + 1)] LL D c n := (Submodule.mkQ _).comp x
  have hπ0 : ∀ m, π m = 0 ↔ ∃ m', (v * fontaineTheta S.R p (xiN S (n + 1))) • red D c (n + 1 + 1) m' =
      v • red D c (n + 1) m := fun m =>
    (Submodule.Quotient.mk_eq_zero _).trans (mem_H_iff D c (n + 1) hv' _)
  have hle : (D.toLie G).toAddMonoidHom.ker ≤ π.toAddMonoidHom.ker := fun f hf => by
    obtain ⟨m, hm⟩ := (D.mem_Fil G f).1 hf
    exact (hπ0 f).2 ⟨m, by rw [red_of_φ_eq D c _ hm, mul_smul]⟩
  let lam := (D.toLie G).toAddMonoidHom.liftOfSurjective (D.toLie_surjective G) ⟨π.toAddMonoidHom, hle⟩
  have hl : ∀ m, lam (D.toLie G m) = π m := fun m =>
    AddMonoidHom.liftOfRightInverse_comp_apply (D.toLie G).toAddMonoidHom _ _ _ m
  have hI : Module.IsTorsionBySet S.R (LL D c n) (Ideal.span {fontaineTheta S.R p (xiN S (n + 1))}) := by
    rw [Module.isTorsionBySet_span_singleton_iff]
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _ (x := _ • y)).2 (theta_xiN_smul_mem D c n _ y.2)
  letI := hI.module
  refine ⟨lam, fun m y h => (hl m).trans (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun j => ?_))),
    fun s hs => exists_addEquiv S.surj (thetaPhiInv S (n + 1)).surjective s _ Ideal.Quotient.mk_surjective
      (fun a => by rw [hs, thetaPhiInv_apply]) (fun _ _ => rfl) _ (D.toLie_surjective G) π (fun q => ?_) lam hl
      fun m hm => ?_⟩
  · refine isSMulRegular_zeta_sub_one S n (Eq.trans ?_ (congrFun h j))
    rw [hv]
    change _ * (v * thetaPhiInv S (n + 1) (coord D c m j)) = _
    rw [thetaPhiInv_apply, ← mul_assoc]
    rfl
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨m, hm⟩ := (mem_H_iff D c n hv _).1 y.2
    exact ⟨m, congrArg Submodule.Quotient.mk (Subtype.ext hm)⟩
  · obtain ⟨m', h⟩ := (hπ0 m).1 hm
    obtain ⟨f, hf⟩ := D.exists_φ_eq S G.dual m'
    refine ⟨f, (D.mem_Fil G f).2 ⟨m', hf⟩, mem_ker_smul_top (D.rank_eq S G.dual) (inj D c) (coord D c) _
      (thetaPhiInv S (n + 1)).surjective (by rw [thetaPhiInv_mu]; exact isSMulRegular_zeta_sub_one S n)
      (coord_inj D c) _ ?_⟩
    rw [mul_smul, ← red_of_φ_eq D c _ hf] at h
    change red D c (n + 1) (m - f) = 0
    rw [map_sub, sub_eq_zero]
    exact funext fun j => hr (congrFun h j).symm
end GlobalTheory.PerfdLat.LieTwist
