-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_chart
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:17:05.368247+00:00
-- url     : https://prove2.me/submissions/f7ee920b-89f1-40f5-994d-c38ab040a26f

import Definitions.hex_21.hex_52.Def_HodgeComputerFPT_Cyclic_W16Helper
import Definitions.hex_0c.hex_14.Def_HodgeComputerFPT_Cyclic_W16Charts

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section GlobalQIChartProof

private lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z : ProjSecAway e₀ y) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

private lemma openImmersion_le_preimage_image {X : Scheme.{u}} (U : X.Opens) (W : U.toScheme.Opens) :
    W ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ W) :=
  fun x hx => ⟨x, hx, rfl⟩

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}
variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

omit [CharZero K] in
private lemma eigenChainMap_algEquiv_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (ωA : A →ₐ[K] A) (ωB : B →ₐ[K] B)
    (hcomm : e.toAlgHom.comp ωA = ωB.comp e.toAlgHom) (μ : K)
    (hchain : (deRhamComplexMap ωB).comp (deRhamComplexMap e.toAlgHom) =
      (deRhamComplexMap e.toAlgHom).comp (deRhamComplexMap ωA)) :
    (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
      (deRhamComplexMap e.toAlgHom) hchain μ).IsQuasiIso := by
  let fwd := eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
    (deRhamComplexMap e.toAlgHom) hchain μ
  let bwd := eigenChainMap (ωC := deRhamComplexMap ωB) (ωD := deRhamComplexMap ωA)
    (deRhamComplexMap e.symm.toAlgHom) (by
      apply KChainMap.ext; intro n; cases n with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat p =>
        change (deRhamMap ωA p).comp (deRhamMap e.symm.toAlgHom p) =
          (deRhamMap e.symm.toAlgHom p).comp (deRhamMap ωB p)
        rw [← deRhamMap_comp, ← deRhamMap_comp]; congr 1
        ext y; apply e.injective
        have h := congrArg (fun φ => φ (e.symm y)) hcomm
        simpa using h) μ
  have hba : bwd.comp fwd = KChainMap.id _ := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K A p := ω
      change deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω') = ω'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by ext z; exact e.symm_apply_apply z
      rw [h1, deRhamMap_id, LinearMap.id_apply]
  have hab : fwd.comp bwd = KChainMap.id _ := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K B p := ω
      change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω') = ω'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K B := by ext z; exact e.apply_symm_apply z
      rw [h1, deRhamMap_id, LinearMap.id_apply]
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨bwd.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp bwd fwd n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (bwd.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp fwd bwd n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz
    exact hz

private lemma w16CovHSecEquiv_deckAut {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K)
        (MvPolynomial.X (w16Pair (α 0)).1 * (w16InterTail H α * H)))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α * H)
        (SetLike.mul_mem_graded (w16InterTail_mem hS.isHomog α) (mem_P3Grad_of_isHomog K hS.isHomog)))) :
    w16CovHSecEquiv hS α (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      secPullback (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
        (w16CovHSecEquiv hS α x) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * (G * H))
  have hdeg := (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
    (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
      (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
      (CubicExt.deckAut ζ (zeta_cube hζ) x))
  rw [tkAwayXiGEquivCubicExt_deckAut] at hcast
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge
    (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
      (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)) x)
  let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
        (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
        (CubicExt.deckAut ζ (zeta_cube hζ) x))
  let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
      (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) :=
    projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H)
        (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)) x)
  have hle_ω : Proj.basicOpen (cyclicGrading K H)
        (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) ≤
      omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X i * (G * H))) :=
    (Proj.map_preimage_basicOpen _ _ _).ge
  have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y2 =
      secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y1 :=
    hmap.trans hcast
  have hle_img : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))) := by
    rw [← smoothCover16TH_inter_image_eq hS α]
    exact openImmersion_le_preimage_image (openTH hS.isHomog) ((smoothCover16TH hS).inter α)
  have hle_img_ω : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
      Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H (MvPolynomial.X i * (G * H)))) := by
    rw [congrArg (Proj.basicOpen (cyclicGrading K H)) hfix]; exact hle_img
  have hpull := congrArg (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω) hcast'
  have hpullR : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω).comp
      (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
      secPullback (f := (openTH hS.isHomog).ι) rfl hle_img :=
    secPullback_comp_secRes _ _ _
  have hpullL : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img_ω).comp
      (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) =
      (secPullback (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)).comp
      (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img) := by
    have hL1 := secPullback_comp (f := (openTH hS.isHomog).ι) (g := omegaTK K H hS.isHomog ζ hζ)
      (sX := sTH hS.isHomog) rfl (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_img_ω hle_ω
    have hR1 := secPullback_comp (f := omegaTH hS ζ hζ) (g := (openTH hS.isHomog).ι)
      (omegaTH_comp_sTH hS ζ hζ) (sY := sTH hS.isHomog) rfl
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α) hle_img
    have hcongr : ∀ {f1 f2 : (openTH hS.isHomog).toScheme ⟶ CyclicThreefold K H hS.isHomog}
        (hfg : f1 = f2) (hsf : f1 ≫ sT K H hS.isHomog = sTH hS.isHomog)
        (hsg : f2 ≫ sT K H hS.isHomog = sTH hS.isHomog)
        (hle1 : (smoothCover16TH hS).inter α ≤
          f1 ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))))
        (hle2 : (smoothCover16TH hS).inter α ≤
          f2 ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H)))),
        secPullback hsf hle1 = secPullback hsg hle2 := by
      intro f1 f2 hfg; subst hfg; intro _ _ _ _; rfl
    exact hL1.trans ((hcongr (omegaTH_comp_ι hS ζ hζ).symm _ _ _ _).trans hR1.symm)
  exact ((congrArg (fun φ => φ y1) hpullR).symm.trans hpull.symm).trans (congrArg (fun φ => φ y2) hpullL)

omit [CharZero K] in
private lemma eigenChainMap_isQuasiIso_of_algEquiv_square {A₁ B₁ A₂ B₂ : Type u}
    [CommRing A₁] [CommRing B₁] [CommRing A₂] [CommRing B₂]
    [Algebra K A₁] [Algebra K B₁] [Algebra K A₂] [Algebra K B₂]
    (e1 : A₁ ≃ₐ[K] B₁) (e2 : A₂ ≃ₐ[K] B₂)
    (f : A₁ →ₐ[K] A₂) (g : B₁ →ₐ[K] B₂)
    (ωA1 : A₁ →ₐ[K] A₁) (ωA2 : A₂ →ₐ[K] A₂) (ωB1 : B₁ →ₐ[K] B₁) (ωB2 : B₂ →ₐ[K] B₂)
    (hfg : e2.toAlgHom.comp f = g.comp e1.toAlgHom)
    (hω1 : e1.toAlgHom.comp ωA1 = ωB1.comp e1.toAlgHom)
    (hω2 : e2.toAlgHom.comp ωA2 = ωB2.comp e2.toAlgHom)
    (μ : K)
    (hf_comm : (deRhamComplexMap ωA2).comp (deRhamComplexMap f) = (deRhamComplexMap f).comp (deRhamComplexMap ωA1))
    (hg_comm : (deRhamComplexMap ωB2).comp (deRhamComplexMap g) = (deRhamComplexMap g).comp (deRhamComplexMap ωB1))
    (hf_qis : (eigenChainMap (ωC := deRhamComplexMap ωA1) (ωD := deRhamComplexMap ωA2)
      (deRhamComplexMap f) hf_comm μ).IsQuasiIso) :
    (eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωB2)
      (deRhamComplexMap g) hg_comm μ).IsQuasiIso := by
  have he1_alg : e1.symm.toAlgHom.comp ωB1 = ωA1.comp e1.symm.toAlgHom := by
    ext y; apply e1.injective
    have h := congrArg (fun φ => φ (e1.symm y)) hω1
    simpa using h.symm
  have he1_comm : (deRhamComplexMap ωA1).comp (deRhamComplexMap e1.symm.toAlgHom) =
      (deRhamComplexMap e1.symm.toAlgHom).comp (deRhamComplexMap ωB1) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap ωA1 p).comp (deRhamMap e1.symm.toAlgHom p) =
        (deRhamMap e1.symm.toAlgHom p).comp (deRhamMap ωB1 p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, he1_alg]
  have he2_comm : (deRhamComplexMap ωB2).comp (deRhamComplexMap e2.toAlgHom) =
      (deRhamComplexMap e2.toAlgHom).comp (deRhamComplexMap ωA2) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap ωB2 p).comp (deRhamMap e2.toAlgHom p) =
        (deRhamMap e2.toAlgHom p).comp (deRhamMap ωA2 p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, hω2]
  have he1_qis := eigenChainMap_algEquiv_isQuasiIso e1.symm ωB1 ωA1 he1_alg μ he1_comm
  have he2_qis := eigenChainMap_algEquiv_isQuasiIso e2 ωA2 ωB2 hω2 μ he2_comm
  let e1Inv := eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωA1)
    (deRhamComplexMap e1.symm.toAlgHom) he1_comm μ
  let e2Chain := eigenChainMap (ωC := deRhamComplexMap ωA2) (ωD := deRhamComplexMap ωB2)
    (deRhamComplexMap e2.toAlgHom) he2_comm μ
  let fChain := eigenChainMap (ωC := deRhamComplexMap ωA1) (ωD := deRhamComplexMap ωA2)
    (deRhamComplexMap f) hf_comm μ
  have hfact : eigenChainMap (ωC := deRhamComplexMap ωB1) (ωD := deRhamComplexMap ωB2)
      (deRhamComplexMap g) hg_comm μ = (e2Chain.comp fChain).comp e1Inv := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat p =>
      apply LinearMap.ext; rintro ⟨ω, _⟩; apply Subtype.ext
      let ω' : deRhamModule K B₁ p := ω
      change deRhamMap g p ω' = deRhamMap e2.toAlgHom p (deRhamMap f p (deRhamMap e1.symm.toAlgHom p ω'))
      have h1 : e1.toAlgHom.comp e1.symm.toAlgHom = AlgHom.id K B₁ := by ext z; exact e1.apply_symm_apply z
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, hfg,
          ← LinearMap.comp_apply, ← deRhamMap_comp, AlgHom.comp_assoc, h1, AlgHom.comp_id]
  rw [hfact]
  exact (he2_qis.comp hf_qis).comp he1_qis

lemma resOpenTHW16_local_eigen_isQuasiIso (q : ℕ) (α : Fin (q + 1) → Fin 16) :
    let ω1_loc := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
    let ω2_loc := secPullback (omegaTH_comp_sTH hS ζ hζ)
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
    let j_loc := secPullback (f := (openTH hS.isHomog).ι) rfl
      (smoothCover16TH_inter_le_j_preimage hS α)
    ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
        (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
      (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
        (deRhamComplexMap j_loc) hchain ζ).IsQuasiIso := by
  intro ω1_loc ω2_loc j_loc hchain
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  let A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)
  let B := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))
  let f : A →ₐ[K] B := projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hS.isHomog) (mul_assoc (MvPolynomial.X i) G H).symm
  let hA := hInAway K H hS.isHomog i G hG
  let hB := hInAway K H hS.isHomog i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog))
  have hfH : f hA = hB := by
    apply HomogeneousLocalization.val_injective
    dsimp only [f, hA, hB, hInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; ring⟩
  let e1 := w16CovSecEquiv hS α
  let eCast : CubicExt (f hA) ≃ₐ[K] CubicExt hB :=
    { toFun := fun z => z.cast hfH
      invFun := fun z => z.cast hfH.symm
      left_inv := fun _ => CubicExt.ext rfl rfl rfl
      right_inv := fun _ => CubicExt.ext rfl rfl rfl
      map_mul' := fun x y => CubicExt.ext (by simp [CubicExt.cast, CubicExt.mul_p0, hfH])
        (by simp [CubicExt.cast, CubicExt.mul_p1, hfH]) rfl
      map_add' := fun _ _ => CubicExt.ext rfl rfl rfl
      commutes' := fun _ => CubicExt.ext rfl rfl rfl }
  let e2 := eCast.trans (w16CovHSecEquiv hS α)
  let fCub : CubicExt hA →ₐ[K] CubicExt (f hA) := CubicExt.map f
  have hmul_ob : ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
      ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H := by
    rw [← map_mul, mul_assoc]
  have hj_comm : e2.toAlgHom.comp fCub = j_loc.comp e1.toAlgHom := by
    ext x
    have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG))
      (by omega) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
      hmul_ob
      (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩)
      (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)
    have haway := tkAwayXiGEquivCubicExt_awayMap_H K H hS.isHomog i G hG x
    have hle_img : (smoothCover16TH hS).inter α ≤ (openTH hS.isHomog).ι ⁻¹ᵁ
        Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * (G * H))) := by
      rw [← smoothCover16TH_inter_image_eq hS α]
      exact openImmersion_le_preimage_image _ _
    have hlhs : e2 (fCub x) =
        secPullback (f := (openTH hS.isHomog).ι) rfl hle_img
          (projBasicOpenSecEquiv (tkZeroEquiv K H)
            ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
              (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)
            (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
              hmul_ob
              (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x))) := by
      change secPullback (f := (openTH hS.isHomog).ι) rfl hle_img (projBasicOpenSecEquiv _ _ _
          (tkAwayXiGEquivCubicExt K H hS.isHomog i (G * H) _ ((CubicExt.map f x).cast hfH))) = _
      exact congrArg (fun z => secPullback (f := (openTH hS.isHomog).ι) rfl hle_img
        (projBasicOpenSecEquiv _ _ _ z)) haway.symm
    let y : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X i * G))) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)) (by omega)
        (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)
    have hres' : (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i)
            (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hS.isHomog)))) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog))
            hmul_ob
            (tkAwayXiGEquivCubicExt K H hS.isHomog i G hG x)) :
          Sec (sT K H hS.isHomog) _) =
        secRes (sT K H hS.isHomog)
          (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩) y :=
      hres.symm
    have hcomm_j : (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img).comp
        (secRes (sT K H hS.isHomog)
          (Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H H, hmul_ob⟩)) =
        j_loc.comp (secRes (sT K H hS.isHomog) (le_of_eq (smoothCover16T_inter_eq hS α))) := by
      dsimp only [j_loc]
      rw [secPullback_comp_secRes, secPullback_comp_secRes]
    exact (hlhs.trans (congrArg (secPullback (f := (openTH hS.isHomog).ι) rfl hle_img) hres')).trans
      (congrArg (fun φ => φ y) hcomm_j)
  have hω1_comm : e1.toAlgHom.comp (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      ω1_loc.comp e1.toAlgHom := by
    ext x; exact w16CovSecEquiv_deckAut hS ζ hζ α x
  have hω2_comm : e2.toAlgHom.comp (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      ω2_loc.comp e2.toAlgHom := by
    ext x
    change w16CovHSecEquiv hS α ((CubicExt.deckAut ζ (zeta_cube hζ) x).cast hfH) =
      ω2_loc (w16CovHSecEquiv hS α (x.cast hfH))
    exact w16CovHSecEquiv_deckAut hS ζ hζ α (x.cast hfH)
  have hfCub_comm : (deckDeRhamChain (h := f hA) ζ hζ).comp (deRhamComplexMap fCub) =
      (deRhamComplexMap fCub).comp (deckDeRhamChain (h := hA) ζ hζ) := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap _ p).comp (deRhamMap fCub p) = (deRhamMap fCub p).comp (deRhamMap _ p)
      rw [← deRhamMap_comp, ← deRhamMap_comp]; congr 1
      ext x <;> simp [fCub, CubicExt.map, CubicExt.deckAut, map_smul]
  have hfCub_qis : (eigenChainMap (ωC := deckDeRhamChain (h := hA) ζ hζ)
      (ωD := deckDeRhamChain (h := f hA) ζ hζ) (deRhamComplexMap fCub) hfCub_comm ζ).IsQuasiIso := by
    have hloc := isLocalization_away_hInAway K H hS.isHomog i G hG
    by_cases heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2
    · have hu : IsUnit hA := isUnit_hInAway_of_eq hS α heq
      have hf_bij : Function.Bijective f := by
        let _ : Algebra A B := f.toRingHom.toAlgebra
        have _ : IsLocalization (Submonoid.powers hA) B := hloc
        refine ⟨fun a₁ a₂ heq' => ?_, fun b => ?_⟩
        · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers hA) B).mp heq'
          exact (hu.pow n).mul_left_cancel hn
        · obtain ⟨⟨a, _, n, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers hA) b
          obtain ⟨u, hu_eq⟩ := hu.pow n
          refine ⟨a * (u⁻¹ : Aˣ), ?_⟩
          apply ((hu.pow n).map f.toRingHom).mul_right_cancel
          change f (a * (u⁻¹ : Aˣ)) * f (hA ^ n) = b * f (hA ^ n)
          have hu_inv : a * (u⁻¹ : Aˣ) * hA ^ n = a := by
            rw [mul_assoc, ← hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          rw [← map_mul, hu_inv]
          exact hb.symm
      let ef : A ≃ₐ[K] B := AlgEquiv.ofBijective f hf_bij
      let efCub : CubicExt hA ≃ₐ[K] CubicExt (f hA) :=
        AlgEquiv.ofBijective fCub ⟨fun x y hxy => CubicExt.ext
          (ef.injective (congrArg CubicExt.p0 hxy))
          (ef.injective (congrArg CubicExt.p1 hxy))
          (ef.injective (congrArg CubicExt.p2 hxy)),
          fun y => ⟨⟨ef.symm y.p0, ef.symm y.p1, ef.symm y.p2⟩,
            CubicExt.ext (ef.apply_symm_apply y.p0) (ef.apply_symm_apply y.p1)
              (ef.apply_symm_apply y.p2)⟩⟩
      exact eigenChainMap_algEquiv_isQuasiIso efCub
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
        (by ext z <;> simp [efCub, fCub, CubicExt.map, CubicExt.deckAut, map_smul])
        ζ hfCub_comm
    · let D := smoothChartData_w16 hS α heq
      have hreg : ∀ a : A, hA * a = 0 → a = 0 := by
        intro a ha
        have hH_ne : H ≠ 0 := by
          intro hH0
          obtain ⟨Deg, hDeg⟩ := hS.jac_irrel
          have hmem := hDeg 0
          have hbot : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) = ⊥ := by
            rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; simp [hH0]
          rw [hbot, Ideal.mem_bot] at hmem
          have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 0 Deg)) hmem
          rw [MvPolynomial.coeff_X_pow] at hc
          simp only [↓reduceIte, MvPolynomial.coeff_zero] at hc
          exact one_ne_zero hc
        by_cases hXG0 : MvPolynomial.X i * G = 0
        · apply HomogeneousLocalization.val_injective
          obtain ⟨n, p, hp, ha_eq⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
          rw [← ha_eq, HomogeneousLocalization.Away.val_mk, ProjSecAway.val_zero, ← Localization.mk_zero 1,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨⟨0, ⟨1, by simp [hXG0]⟩⟩, by simp⟩
        · have hG_ne : G ≠ 0 := fun h0 => hXG0 (by simp [h0])
          obtain ⟨n, p, hp, ha_eq⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
          have hv := congrArg HomogeneousLocalization.val ha
          rw [ProjSecAway.val_mul, ProjSecAway.val_zero, ← ha_eq] at hv
          change (HomogeneousLocalization.Away.mk (P3Grad K) _ 6 (H * G ^ 6) _).val *
              (HomogeneousLocalization.Away.mk (P3Grad K) _ n p hp).val = 0 at hv
          rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
              Localization.mk_mul, ← Localization.mk_zero 1,
              Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
          obtain ⟨⟨_, k, rfl⟩, hk⟩ := hv
          simp only [OneMemClass.coe_one, one_mul, mul_zero, Submonoid.coe_mul] at hk
          have hp0 : p = 0 := by
            rcases mul_eq_zero.mp hk with hk0 | hrest
            · exact absurd hk0 (pow_ne_zero k hXG0)
            · rcases mul_eq_zero.mp hrest with hHG | hp0
              · rcases mul_eq_zero.mp hHG with hH0 | hG6
                · exact absurd hH0 hH_ne
                · exact absurd hG6 (pow_ne_zero 6 hG_ne)
              · exact hp0
          apply HomogeneousLocalization.val_injective
          rw [← ha_eq, HomogeneousLocalization.Away.val_mk, hp0, Localization.mk_zero, ProjSecAway.val_zero]
      exact affine_cyclic_pole_isQuasiIso D f hloc ζ hζ hreg
  exact eigenChainMap_isQuasiIso_of_algEquiv_square e1 e2 fCub j_loc
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    ω1_loc ω2_loc hj_comm hω1_comm hω2_comm ζ hfCub_comm hchain hfCub_qis

end GlobalQIChartProof

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.ResOpenTHLocalQIProp.{u} where
  resOpenTHW16_local_eigen_isQuasiIso := @FptCyclicHomotopy.resOpenTHW16_local_eigen_isQuasiIso.{u}
