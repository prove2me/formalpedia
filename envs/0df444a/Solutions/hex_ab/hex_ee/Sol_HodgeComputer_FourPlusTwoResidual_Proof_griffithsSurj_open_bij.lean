-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_bij
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:01:37.522177+00:00
-- url     : https://prove2.me/submissions/b60d9244-985e-48c3-af27-e5e265b2612b

import Definitions.hex_73.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_OpenPairHelper
import Theorems.hex_f4.hex_05.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_glue

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenBijProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma openZetaToEulerFun_glue_cocycle (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) :
    let c0 : cechObj (sT K H hH) (openTH_V hH) p 0 := fun β =>
      deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0))
    cechDiff (sT K H hH) (openTH_V hH) p 0 c0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_glue.{u}.openZetaToEulerFun_glue_cocycle hH ζ hζ p α

omit [CharZero K] in
private lemma deRhamMap_res_om_eq_smul {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (res : A →ₐ[K] B) (om : A →ₐ[K] A) (e : C ≃ₐ[K] B) (deck : C →ₐ[K] C)
    (hcomm : res.comp om = e.toAlgHom.comp (deck.comp (e.symm.toAlgHom.comp res)))
    (ζ : K) (p : ℕ) (ω : deRhamModule K A p) (z1 : deRhamModule K C p)
    (hres : deRhamMap res p ω = deRhamMap e.toAlgHom p z1)
    (hz1 : deRhamMap deck p z1 = ζ • z1) :
    deRhamMap res p (deRhamMap om p ω) = ζ • deRhamMap e.toAlgHom p z1 := by
  have hevi : deRhamMap e.symm.toAlgHom p (deRhamMap res p ω) = z1 := by
    rw [hres, ← LinearMap.comp_apply, ← deRhamMap_comp]
    have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K C := by ext a; exact e.symm_apply_apply a
    rw [hid, deRhamMap_id, LinearMap.id_apply]
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomm,
      deRhamMap_comp, deRhamMap_comp, deRhamMap_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hevi, hz1, map_smul]

private lemma openZetaToEulerFun_glue_eig (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hS.isHomog p)
    (ω : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p)
    (hω_res : ∀ i : Fin 4, deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α i) :
    ω ∈ eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) := by
  refine (mem_eigenSubmodule_iff (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
    (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) ω).mpr ?_
  change deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω = ζ • ω
  apply (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).inj
  funext α0
  let i := α0 0
  have hα_eq : opensInter (openTH_V hS.isHomog) α0 = openTH_V hS.isHomog i := by
    apply le_antisymm (opensInter_le (openTH_V hS.isHomog) α0 0)
    exact le_iInf fun k => by rw [Fin.eq_zero k]
  have hfac : ∀ η : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p,
      deRhamSecRes (sT K H hS.isHomog)
        (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) α0) p η =
      deRhamSecRes (sT K H hS.isHomog) (le_of_eq hα_eq) p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p η) :=
    fun η => (deRhamSecRes_comp_apply (sT K H hS.isHomog) _ _ p η).symm
  change deRhamSecRes (sT K H hS.isHomog) _ p (deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω) =
    deRhamSecRes (sT K H hS.isHomog) _ p (ζ • ω)
  refine (hfac _).trans ((congrArg (deRhamSecRes (sT K H hS.isHomog) (le_of_eq hα_eq) p) ?_).trans (hfac _).symm)
  have hrhs : deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p (ζ • ω) =
      ζ • openTH_omegaLoc hS.isHomog ζ hζ p α i :=
    (map_smul _ ζ ω).trans (congrArg (ζ • ·) (hω_res i))
  let z := etale_twisted_equiv (openTH_hhu hS.isHomog i) ζ hζ p (deRhamMap (openTH_rho hS.isHomog i) p α.1.1)
  have h1 : deRhamMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom p z.1 = ζ • z.1 :=
    (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) z.1).mp z.2
  exact (deRhamMap_res_om_eq_smul
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))
    (omegaOpenTHAlg hS ζ hζ) (openTH_eVi hS.isHomog i)
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    (openTH_omega_comm_eVi hS ζ hζ i) ζ p ω z.1 (hω_res i) h1).trans hrhs.symm

private lemma openTH_locHToXiH0_inj (hS : SmoothSextic K H) (p : ℕ) :
    Function.Injective (deRhamMap (openTH_locHToXiH H 0) p) := by
  have hH_ne : H ≠ 0 := smoothSextic_ne_zero hS
  have hring_inj : Function.Injective (openTH_locHToXiH H 0) := by
    intro x y hxy
    obtain ⟨⟨a, _, m, rfl⟩, hx⟩ := IsLocalization.surj (Submonoid.powers H) x
    obtain ⟨⟨b, _, n, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers H) y
    change x * toPolyLoc H (H ^ m) = toPolyLoc H a at hx
    change y * toPolyLoc H (H ^ n) = toPolyLoc H b at hy
    have hmul : openTH_locHToXiH H 0 (x * toPolyLoc H (H ^ (m + n))) =
        openTH_locHToXiH H 0 (y * toPolyLoc H (H ^ (m + n))) := by rw [map_mul, map_mul, hxy]
    have h1 : x * toPolyLoc H (H ^ (m + n)) = toPolyLoc H (a * H ^ n) := by
      rw [pow_add, map_mul, ← mul_assoc, hx, map_mul]
    have h2 : y * toPolyLoc H (H ^ (m + n)) = toPolyLoc H (b * H ^ m) := by
      rw [pow_add, mul_comm (H ^ m), map_mul, ← mul_assoc, hy, map_mul]
    rw [h1, h2, openTH_locHToXiH_toPolyLoc H 0, openTH_locHToXiH_toPolyLoc H 0] at hmul
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq
      (M := Submonoid.powers (MvPolynomial.X (0 : Fin 4) * H)) hmul
    have hne : (MvPolynomial.X (0 : Fin 4) * H) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero (MvPolynomial.X_ne_zero 0) hH_ne)
    have hab : a * H ^ n = b * H ^ m := mul_left_cancel₀ hne hk
    have hu : IsUnit (toPolyLoc H (H ^ (m + n))) := by
      rw [map_pow]; exact (isUnit_toPolyLoc_H H).pow (m + n)
    exact hu.mul_right_cancel (h1.trans ((congrArg (toPolyLoc H) hab).trans h2.symm))
  let b0 : Module.Basis (Fin 4) (Localization.Away (MvPolynomial.X (0 : Fin 4) * H))
      (KaehlerDifferential K (Localization.Away (MvPolynomial.X (0 : Fin 4) * H))) :=
    ((polyBasis (K := K)).baseChange _).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) _)
  have hb0 : ∀ r : Fin 4, kaehlerMap (openTH_locHToXiH H 0) (locBasis H r) = b0 r := fun r => by
    rw [locBasis_apply, kaehlerMap_D, openTH_locHToXiH_toPolyLoc H 0]
    change _ = (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (Poly4 K) _)
      (((polyBasis (K := K)).baseChange _) r)
    rw [Module.Basis.baseChange_apply, polyBasis_apply,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  intro u v huv
  exact Subtype.ext (deRhamAlgMap_injective_of_basis (locBasis H) b0 (openTH_locHToXiH H 0) hring_inj hb0
    (congrArg Subtype.val huv))

private lemma openZetaToEulerFun_glue_apply (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hS.isHomog p)
    (ω : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p)
    (hω_eig : ω ∈ eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hω_res0 : deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α 0) :
    openZetaToEulerFun hS ζ hζ p ⟨ω, hω_eig⟩ = α := by
  apply Subtype.ext; apply Subtype.ext
  apply openTH_locHToXiH0_inj hS p
  apply (etale_twisted_equiv (openTH_isUnit_H_away H 0) ζ hζ p).injective
  apply Subtype.ext; apply Subtype.ext
  let x := (openZetaToEulerFun hS ζ hζ p ⟨ω, hω_eig⟩).1.1
  let cMap0 := cubicExtMapOfEq (openTH_locHToXiH H 0) (openTH_locHToXiH_toPolyLoc H 0 H)
  have h0 : deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1 =
      CubicExt.uElem (h := toPolyLoc H H) •
        deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x.1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ⟨ω, hω_eig⟩))).symm
  have hL : (etale_twisted_equiv (openTH_isUnit_H_away H 0) ζ hζ p (deRhamMap (openTH_locHToXiH H 0) p x)).1.1 =
      deRhamAlgMap cMap0 (deRhamAlgMap (openTHToCubicLoc hS.isHomog) ω.1) :=
    (deRhamAlgMap_u_smul_comm cMap0 (openTH_locHToXiH H 0)
      (by apply CubicExt.ext <;> simp [cMap0, cubicExtMapOfEq, CubicExt.uElem])
      (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [cMap0, cubicExtMapOfEq, CubicExt.ofBase]) x.1).symm.trans
      (congrArg (deRhamAlgMap cMap0) h0.symm)
  have hsq := (deRhamAlgMap_square (openTH_iotaCub hS.isHomog 0)
    ((openTH_eVi hS.isHomog 0).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0)))
    cMap0 (openTHToCubicLoc hS.isHomog)
    (openTH_hdiag hS.isHomog 0) ω.1).symm
  have hres0' : deRhamAlgMap ((openTH_eVi hS.isHomog 0).symm.toAlgHom.comp
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0))) ω.1 =
      (etale_twisted_equiv (openTH_hhu hS.isHomog 0) ζ hζ p (deRhamMap (openTH_rho hS.isHomog 0) p α.1.1)).1.1 :=
    (deRhamAlgMap_comp_apply_eq (openTH_eVi hS.isHomog 0).symm.toAlgHom
      (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog 0)) _ rfl ω.1).symm.trans
      ((congrArg (fun u => (deRhamMap (openTH_eVi hS.isHomog 0).symm.toAlgHom p u).1) hω_res0).trans
        (congrArg Subtype.val (deRhamMap_algEquiv_symm_apply (openTH_eVi hS.isHomog 0) p _)))
  refine hL.trans (hsq.trans ((congrArg (deRhamAlgMap (openTH_iotaCub hS.isHomog 0)) hres0').trans ?_))
  exact deRhamAlgMap_u_cancel_smul (openTH_iotaCub hS.isHomog 0) (projSecToLocAway K (MvPolynomial.X 0 * H))
    ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X (0 : Fin 4) * H)) (MvPolynomial.X 0)) ^ 2)
    (openTH_iotaCub_u_mul_xi_sq hS.isHomog 0)
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (deRhamMap (openTH_rho hS.isHomog 0) p α.1.1).1 (deRhamAlgMap (openTH_locHToXiH H 0) α.1.1.1)
    (congrArg Subtype.val (openTH_rho_scale hS.isHomog p 0 α))

/-- **Bijectivity of `openZetaToEulerFun hS ζ hζ p` for EVERY `p : ℕ`**, proved via the 4-open
affine cover `{D_+(ofBase (X_i * H))}_{i=0}^3` of `openTH`! -/
theorem openZetaToEulerFun_bijective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (openZetaToEulerFun hS ζ hζ p) := by
  refine ⟨openZetaToEulerFun_injective hS ζ hζ p, fun α => ?_⟩
  let c0 : cechObj (sT K H hS.isHomog) (openTH_V hS.isHomog) p 0 := fun β =>
    deRhamSecRes (sT K H hS.isHomog) (opensInter_le (openTH_V hS.isHomog) β 0) p
      (openTH_omegaLoc hS.isHomog ζ hζ p α (β 0))
  obtain ⟨ω, hω_spec⟩ := (cechAugExact_of_affine (sT K H hS.isHomog) (openTH_W_aff hS.isHomog)
    (openTH_V hS.isHomog) (openTH_V_aff hS.isHomog) (openTH_V_cov hS.isHomog) p).exact0 c0
    (openZetaToEulerFun_glue_cocycle hS.isHomog ζ hζ p α)
  have hω_res : ∀ i : Fin 4, deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω =
      openTH_omegaLoc hS.isHomog ζ hζ p α i := fun i => by
    have h0 := congrFun hω_spec (fun _ : Fin 1 => i)
    change deRhamSecRes (sT K H hS.isHomog)
        (opensInter_le_of_le (fun j => by rw [← openTH_V_cov hS.isHomog]; exact le_iSup _ j) (fun _ : Fin 1 => i)) p ω =
      c0 (fun _ : Fin 1 => i) at h0
    have hopen : opensInter (openTH_V hS.isHomog) (fun _ : Fin 1 => i) = openTH_V hS.isHomog i := by
      apply le_antisymm (opensInter_le (openTH_V hS.isHomog) _ 0); exact le_iInf fun _ => le_refl _
    have h1 := congrArg (deRhamSecRes (sT K H hS.isHomog) (le_of_eq hopen.symm) p) h0
    dsimp only [c0] at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_id] at h1
    exact h1
  have hω_eig := openZetaToEulerFun_glue_eig hS ζ hζ p α ω hω_res
  exact ⟨⟨ω, hω_eig⟩, openZetaToEulerFun_glue_apply hS ζ hζ p α ω hω_eig (hω_res 0)⟩

omit [CharZero K] in
private lemma isQuasiIso_of_bijective {C D : KComplex K} (f : KChainMap C D)
    (hf : ∀ n : ℤ, Function.Bijective (f.f n)) : f.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (f.f n) (hf n)
  let g : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => by
        apply (e (n + 1)).injective
        have hcomm := LinearMap.congr_fun (f.comm n) ((e n).symm y)
        change f.f (n + 1) (C.d n ((e n).symm y)) = e (n + 1) ((e (n + 1)).symm (D.d n y))
        rw [(e (n + 1)).apply_symm_apply]
        change (f.f (n + 1) ∘ₗ C.d n) ((e n).symm y) = D.d n y
        rw [← hcomm]
        exact congrArg (D.d n) ((e n).apply_symm_apply y) }
  have hfg : f.comp g = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  have hgf : g.comp f = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨g.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp g f n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp g f n).symm y
    rw [hgf, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp f g n).symm z
    rw [hfg, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

/-- `openZetaToEulerChain` is a quasi-isomorphism (in fact a degreewise isomorphism)! -/
theorem openZetaToEulerChain_isQuasiIso (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openZetaToEulerChain hS ζ hζ).IsQuasiIso :=
  isQuasiIso_of_bijective (openZetaToEulerChain hS ζ hζ) fun n => by
    cases n with
    | ofNat p => exact openZetaToEulerFun_bijective hS ζ hζ p
    | negSucc _ =>
      exact ⟨fun x y _ => Subtype.ext rfl, fun y => ⟨0, by change (0 : PUnit) = (y : PUnit); rfl⟩⟩

end OpenBijProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenBijProp.{u} where
  openZetaToEulerFun_bijective := @FptGriffithsSurj.openZetaToEulerFun_bijective.{u}
  openZetaToEulerChain_isQuasiIso := @FptGriffithsSurj.openZetaToEulerChain_isQuasiIso.{u}
