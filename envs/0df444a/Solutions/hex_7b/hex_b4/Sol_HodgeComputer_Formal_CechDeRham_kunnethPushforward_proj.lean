-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethPushforward_proj
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:42:24.242144+00:00
-- url     : https://prove2.me/submissions/e6c85cca-9ee3-48c8-ace1-689cc9ce2c90

import Definitions.hex_82.hex_9b.Def_HodgeComputerFormal_CechDeRham_KunnethPushforward1
import Theorems.hex_39.hex_5b.Thm_HodgeComputer_Formal_CechDeRham_kunnethPushforward_cup_assoc

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

private theorem H_dR_cup_assoc {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (l m n : ℕ)
    (a : H_dR sX hX (Int.ofNat l)) (b : H_dR sX hX (Int.ofNat m)) (c : H_dR sX hX (Int.ofNat n)) :
    H_dR_cast sX hX (congrArg Int.ofNat (Nat.add_assoc l m n))
        (H_dR_cup sX hX (l + m) n (H_dR_cup sX hX l m a b) c) =
      H_dR_cup sX hX l (m + n) a (H_dR_cup sX hX m n b c) :=
  HodgeComputer.Formal.CechDeRham.kunnethPushforward_cup_assoc.{u}.H_dR_cup_assoc sX hX l m n a b c

section SingleSummandProof

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

private lemma kunnethAlgMap_single {A B : KComplex.{u, u} K}
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (p q : ℕ)
    (v : A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q)) :
    kunnethAlgMap A B hA hB (p + q)
        (fun p' q' _ => if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ v else 0 else 0) =
      tensorCohomPair A B hA hB p q v := by
  change ∑ a : Fin (p + q + 1), _ = _
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : r = q) (hsum : Int.ofNat (p + r) = Int.ofNat (p + q)),
        (tensorComplex A B).H_equiv hsum
          (tensorCohomPair A B hA hB p r
            (if hp : p = p then if hq : r = q then hp ▸ hq ▸ v else 0 else 0)) =
          tensorCohomPair A B hA hB p q v := by
      intro r hr hsum; subst hr
      simp only [↓reduceDIte]
      rfl
    exact haux (p + q - p) (Nat.add_sub_cancel_left p q) _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    simp only [hne', ↓reduceDIte, map_zero]

private lemma tensorChainMap_mapH_tensorCohomPair_tmul
    {A₁ B₁ A₂ B₂ : KComplex.{u, u} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂)
    (p q : ℕ) (u : A₁.H (Int.ofNat p)) (v : B₁.H (Int.ofNat q)) :
    (tensorChainMap φ ψ).mapH (Int.ofNat (p + q))
        (tensorCohomPair A₁ B₁ hA₁ hB₁ p q (u ⊗ₜ[K] v)) =
      tensorCohomPair A₂ B₂ hA₂ hB₂ p q
        (φ.mapH (Int.ofNat p) u ⊗ₜ[K] ψ.mapH (Int.ofNat q) v) := by
  induction u using Submodule.Quotient.induction_on with | H a =>
  induction v using Submodule.Quotient.induction_on with | H b =>
  have ha : A₁.d (Int.ofNat p) a.1 = 0 := a.2
  have hb : B₁.d (Int.ofNat q) b.1 = 0 := b.2
  have hu : Submodule.Quotient.mk a = A₁.mkH (Int.ofNat p) a.1 ha := rfl
  have hv : Submodule.Quotient.mk b = B₁.mkH (Int.ofNat q) b.1 hb := rfl
  rw [hu, hv, tensorCohomPair_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH, tensorCohomPair_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  funext p' q' h
  change TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q'))
      (tensorSingle p q (a.1 ⊗ₜ[K] b.1) p' q' h) =
    tensorSingle p q (φ.f (Int.ofNat p) a.1 ⊗ₜ[K] ψ.f (Int.ofNat q) b.1) p' q' h
  dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hp hq
  · subst hp; subst hq; simp
  · simp
  · simp

private lemma cechCupChainMapFun_tensorSingle
    {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)
    (p q : ℕ)
    (x : (cechDeRhamBicomplex sZ W).totObj p)
    (y : (cechDeRhamBicomplex sZ W).totObj q) :
    cechCupChainMapFun sZ W (p + q)
        (tensorSingle (A := cechDeRhamComplex sZ W) (B := cechDeRhamComplex sZ W)
          p q (x ⊗ₜ[K] y)) =
      cechCup sZ W p q x y := by
  change ∑ a : Fin (p + q + 1), _ = _
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : r = q) (hsum : p + r = p + q),
        cechTotCast (cechDeRhamBicomplex sZ W) hsum
          (cechCupPair sZ W p r
            (if hp : p = p then if hq : r = q then hp ▸ hq ▸ (x ⊗ₜ[K] y) else 0 else 0)) =
          cechCup sZ W p q x y := by
      intro r hr hsum; subst hr
      simp only [↓reduceDIte]
      rfl
    exact haux (p + q - p) (Nat.add_sub_cancel_left p q) _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    change cechTotCast (cechDeRhamBicomplex sZ W) _
      (cechCupPair sZ W a.1 (p + q - a.1) (if hp : a.1 = p then _ else 0)) = 0
    simp only [hne', ↓reduceDIte, map_zero]

private lemma cechCupChainMap_mapH_tensorCohomPair_tmul
    {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z)
    (p q : ℕ)
    (u : (cechDeRhamComplex sZ W).H (Int.ofNat p))
    (v : (cechDeRhamComplex sZ W).H (Int.ofNat q)) :
    (cechCupChainMap sZ W).mapH (Int.ofNat (p + q))
        (tensorCohomPair (cechDeRhamComplex sZ W) (cechDeRhamComplex sZ W)
          (cechDeRhamComplex_isNatSupported sZ W) (cechDeRhamComplex_isNatSupported sZ W)
          p q (u ⊗ₜ[K] v)) =
      cechCupH sZ W p q u v := by
  induction u using Submodule.Quotient.induction_on with | H a =>
  induction v using Submodule.Quotient.induction_on with | H b =>
  have ha : (cechDeRhamComplex sZ W).d (Int.ofNat p) a.1 = 0 := a.2
  have hb : (cechDeRhamComplex sZ W).d (Int.ofNat q) b.1 = 0 := b.2
  have hu : Submodule.Quotient.mk a =
      (cechDeRhamComplex sZ W).mkH (Int.ofNat p) a.1 ha := rfl
  have hv : Submodule.Quotient.mk b =
      (cechDeRhamComplex sZ W).mkH (Int.ofNat q) b.1 hb := rfl
  rw [hu, hv, tensorCohomPair_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCupChainMapFun_tensorSingle sZ W p q a.1 b.1

private lemma kunnethCoverMap_single_tmul [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (U : FinAffineCover X) (V : FinAffineCover Y) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)) :
    kunnethCoverMap D hX hY hP U V (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) := by
  let W := D.cover U V
  let u' : (cechDeRhamComplex sX U).H (Int.ofNat p) := (H_dR_equiv sX hX U (Int.ofNat p)).symm u
  let v' : (cechDeRhamComplex sY V).H (Int.ofNat q) := (H_dR_equiv sY hY V (Int.ofNat q)).symm v
  have htot :
      totTensorMap (fun p' => (H_dR_equiv sX hX U (Int.ofNat p')).symm.toLinearMap)
        (fun q' => (H_dR_equiv sY hY V (Int.ofNat q')).symm.toLinearMap) (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      fun p' q' _ =>
        if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ (u' ⊗ₜ[K] v') else 0 else 0 := by
    funext p' q' h
    change TensorProduct.map (H_dR_equiv sX hX U (Int.ofNat p')).symm.toLinearMap
      (H_dR_equiv sY hY V (Int.ofNat q')).symm.toLinearMap
      (if hp : p' = p then if hq : q' = q then hp ▸ hq ▸ (u ⊗ₜ[K] v) else 0 else 0) = _
    split_ifs with hp hq
    · subst hp; subst hq
      exact TensorProduct.map_tmul _ _ u v
    · exact map_zero _
    · exact map_zero _
  have hpr1 : (H_dR_equiv sP hP W (Int.ofNat p)).symm
      (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u) = (D.pr₁ U V).mapH (Int.ofNat p) u' := by
    rw [H_dR_pullback_eq_pullbackChainMap D.h₁ hP hX W U KProdData.coverFst (D.cover_le_fst U V)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  have hpr2 : (H_dR_equiv sP hP W (Int.ofNat q)).symm
      (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) = (D.pr₂ U V).mapH (Int.ofNat q) v' := by
    rw [H_dR_pullback_eq_pullbackChainMap D.h₂ hP hY W V KProdData.coverSnd (D.cover_le_snd U V)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  unfold kunnethCoverMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [htot, kunnethAlgMap_single, H_dR_cup_eq_cechCupH sP hP W p q, hpr1, hpr2]
  congr 1
  have hk : kunnethChainMap D U V =
      (cechCupChainMap sP W).comp (tensorChainMap (D.pr₁ U V) (D.pr₂ U V)) := rfl
  rw [hk, KChainMap.mapH_comp, LinearMap.comp_apply,
    tensorChainMap_mapH_tensorCohomPair_tmul _ _
      (cechDeRhamComplex_isNatSupported sP W) (cechDeRhamComplex_isNatSupported sP W),
    cechCupChainMap_mapH_tensorCohomPair_tmul]

/-- **Single-summand Künneth formula:**
`H_dR_kunnethMap D (single p q (u ⊗ₜ v)) = π₁^* u ⌣ π₂^* v`! -/
theorem H_dR_kunnethMap_single_tmul [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q : ℕ)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q)) :
    H_dR_kunnethMap D hX hY hP (p + q)
        (HdRTensor.single sX hX sY hY p q (u ⊗ₜ[K] v)) =
      H_dR_cup sP hP p q
        (H_dR_pullback D.h₁ hP hX (Int.ofNat p) u)
        (H_dR_pullback D.h₂ hP hY (Int.ofNat q) v) := by
  rw [H_dR_kunnethMap_eq_choice]
  exact kunnethCoverMap_single_tmul D hX hY hP (Classical.choice hX) (Classical.choice hY) p q u v

lemma H_dR_kunnethMap_cast [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) {m n : ℕ} (h : m = n)
    (z : HdRTensor sX hX sY hY m) :
    H_dR_kunnethMap D hX hY hP n (HdRTensor.cast sX hX sY hY h z) =
      H_dR_cast sP hP (congrArg Int.ofNat h) (H_dR_kunnethMap D hX hY hP m z) := by
  subst h; rfl

end SingleSummandProof

section PushforwardProof

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

private lemma H_dR_pullback_eq_id_of_eq_id {Z : Scheme.{u}} [Z.IsSeparated]
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {f : Z ⟶ Z} (hf : f = 𝟙 Z) (hfs : f ≫ sZ = sZ)
    (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR_pullback hfs hZ hZ n = LinearMap.id := by
  subst hf
  exact H_dR_pullback_id sZ hZ n

theorem kunnethPushforward_natural_left {X' P' : Scheme.{u}}
    [X'.IsSeparated] [P'.IsSeparated]
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hFY : F.fY = 𝟙 Y)
    (hX' : Nonempty (FinAffineCover X')) (hP' : Nonempty (FinAffineCover P'))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p d : ℕ)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + d))) :
    H_dR_pullback F.hX hX' hX (Int.ofNat p) (kunnethPushforward D hX hY hP p d tr z) =
      kunnethPushforward D' hX' hY hP' p d tr
        (H_dR_pullback F.hP hP' hP (Int.ofNat (p + d)) z) := by
  let t := (H_dR_kunnethEquiv D hX hY hP (p + d)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + d) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + d)).apply_symm_apply z).symm
  rw [hz, H_dR_kunnethMap_natural_apply F hX' hY hP' hX hY hP (p + d) t,
    kunnethPushforward_kunnethMap, kunnethPushforward_kunnethMap]
  have hYid : H_dR_pullback F.hY hY hY (Int.ofNat d) = LinearMap.id :=
    H_dR_pullback_eq_id_of_eq_id hFY F.hY hY (Int.ofNat d)
  rw [hYid]
  obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat d),
      v = t p d ⟨rfl⟩ := ⟨_, rfl⟩
  rw [← hv]; clear hv
  induction v using TensorProduct.inductionOn with
  | tmul u y =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_smul]
  | add v₁ v₂ h1 h2 =>
    simp only [map_add, h1, h2]

/-- Cup of a single Künneth summand `K(single p' q' t)` with `π₂^* w` stays in a single
summand `K(single p' (q' + q₂) ((id ⊗ (· ⌣ w)) t))`. -/
lemma H_dR_cup_kunneth_single_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p' q' q₂ : ℕ)
    (t : H_dR sX hX (Int.ofNat p') ⊗[K] H_dR sY hY (Int.ofNat q'))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p' q' q₂))
        (H_dR_cup sP hP (p' + q') q₂
          (H_dR_kunnethMap D hX hY hP (p' + q') (HdRTensor.single sX hX sY hY p' q' t))
          (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
      H_dR_kunnethMap D hX hY hP (p' + (q' + q₂))
        (HdRTensor.single sX hX sY hY p' (q' + q₂)
          (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY q' q₂) w) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
      H_dR_kunnethMap_single_tmul, H_dR_kunnethMap_single_tmul, H_dR_cup_assoc,
      H_dR_pullback_cup sP D.h₂ hP hY q' q₂ v w]
  | add t₁ t₂ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, h1, h2]

/-- **Projection Formula for `kunnethPushforward` (single summand):**
`π_{1,*}(K(u ⊗ₜ v) ⌣ π₂^* w) = tr(v ⌣ w) • u`! -/
theorem kunnethPushforward_cup_pullback (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (u : H_dR sX hX (Int.ofNat p)) (v : H_dR sY hY (Int.ofNat q₁))
    (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (u ⊗ₜ[K] v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      tr (H_dR_cast sY hY (congrArg Int.ofNat hq)
        (H_dR_cup sY hY q₁ q₂ v w)) • u := by
  subst hq
  rw [H_dR_cup_kunneth_single_pullback, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.flip_apply, kunnethPushforward_single_tmul, H_dR_cast_refl, LinearEquiv.refl_apply]

/-- General formula for `kunnethPushforward` of `z ⌣ π₂^* w`: depends ONLY on the `(p, q₁)`
Künneth summand of `z`! -/
theorem kunnethPushforward_cup_pullback_eq (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂)) :
    kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
      (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
        ((tr ∘ₗ (H_dR_cast sY hY (congrArg Int.ofNat hq)).toLinearMap ∘ₗ
            LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
          (HdRTensor.proj sX hX sY hY p q₁ rfl
            ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z))) := by
  subst hq
  let t := (H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z
  have hz : z = H_dR_kunnethMap D hX hY hP (p + q₁) t :=
    ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).apply_symm_apply z).symm
  conv_lhs => rw [hz, HdRTensor.eq_sum_single sX hX sY hY (p + q₁) t]
  rw [map_sum, map_sum, LinearMap.sum_apply, map_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem (⟨p, by omega⟩ : Fin (p + q₁ + 1)) (Finset.mem_univ _)]
  · have haux : ∀ (r : ℕ) (hr : q₁ = r) (hsum : p + r = p + q₁),
        kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
            (H_dR_cup sP hP (p + q₁) q₂
              (H_dR_kunnethMap D hX hY hP (p + q₁)
                (HdRTensor.cast sX hX sY hY hsum
                  (HdRTensor.single sX hX sY hY p r (t p r ⟨hsum⟩))))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) =
        (TensorProduct.rid K (H_dR sX hX (Int.ofNat p)))
          ((tr ∘ₗ (H_dR_cast sY hY rfl).toLinearMap ∘ₗ
              LinearMap.flip (H_dR_cup sY hY q₁ q₂) w).lTensor (H_dR sX hX (Int.ofNat p))
            (t p q₁ ⟨rfl⟩)) := by
      intro r hr hsum; rcases hr with rfl
      change kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP _ (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_kunnethMap D hX hY hP (p + q₁) (HdRTensor.single sX hX sY hY p q₁ (t p q₁ ⟨rfl⟩)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) = _
      rw [H_dR_cup_kunneth_single_pullback, kunnethPushforward_kunnethMap]
      change (TensorProduct.rid K _) (tr.lTensor _
        (HdRTensor.proj sX hX sY hY p (q₁ + q₂) rfl
          (HdRTensor.single sX hX sY hY p (q₁ + q₂) _))) = _
      rw [HdRTensor.proj_single_self]
      congr 1
      obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q₁),
          v = t p q₁ ⟨rfl⟩ := ⟨_, rfl⟩
      rw [← hv]; clear hv
      induction v using TensorProduct.inductionOn with
      | tmul u y =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, H_dR_cast_refl, LinearEquiv.refl_apply]
      | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
    exact haux (p + q₁ - p) (Nat.add_sub_cancel_left p q₁).symm _
  · intro a _ hne
    have hne' : a.1 ≠ p := fun he => hne (Fin.ext he)
    have hzero : ∀ (r : ℕ) (hsum : a.1 + r = p + q₁)
        (v : H_dR sX hX (Int.ofNat a.1) ⊗[K] H_dR sY hY (Int.ofNat r)),
        kunnethPushforward D hX hY hP p (q₁ + q₂) tr
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
            (H_dR_cup sP hP (p + q₁) q₂
              (H_dR_kunnethMap D hX hY hP (p + q₁)
                (HdRTensor.cast sX hX sY hY hsum (HdRTensor.single sX hX sY hY a.1 r v)))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) = 0 := by
      intro r hsum v
      have hcup_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (c₁ : H_dR sP hP (Int.ofNat m₁)) (c₂ : H_dR sP hP (Int.ofNat q₂)),
          H_dR_cast sP hP (congrArg Int.ofNat (by omega : m₂ + q₂ = m₁ + q₂))
              (H_dR_cup sP hP m₂ q₂ (H_dR_cast sP hP (congrArg Int.ofNat hm) c₁) c₂) =
            H_dR_cup sP hP m₁ q₂ c₁ c₂ := by
        intro m₁ m₂ hm c₁ c₂; subst hm; rfl
      rw [H_dR_kunnethMap_cast]
      have h1 : H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc p q₁ q₂))
          (H_dR_cup sP hP (p + q₁) q₂
            (H_dR_cast sP hP (congrArg Int.ofNat hsum)
              (H_dR_kunnethMap D hX hY hP (a.1 + r) (HdRTensor.single sX hX sY hY a.1 r v)))
            (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w)) =
        H_dR_cast sP hP (congrArg Int.ofNat (by omega : a.1 + (r + q₂) = p + (q₁ + q₂)))
          (H_dR_cast sP hP (congrArg Int.ofNat (Nat.add_assoc a.1 r q₂))
            (H_dR_cup sP hP (a.1 + r) q₂
              (H_dR_kunnethMap D hX hY hP (a.1 + r) (HdRTensor.single sX hX sY hY a.1 r v))
              (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) := by
        rw [H_dR_cast_trans, ← hcup_cast (a.1 + r) (p + q₁) hsum, H_dR_cast_trans]
      rw [h1, H_dR_cup_kunneth_single_pullback,
        ← H_dR_kunnethMap_cast D hX hY hP (show a.1 + (r + q₂) = p + (q₁ + q₂) by omega),
        kunnethPushforward_kunnethMap]
      have hproj0 : HdRTensor.cast sX hX sY hY (show a.1 + (r + q₂) = p + (q₁ + q₂) by omega)
          (HdRTensor.single sX hX sY hY a.1 (r + q₂)
            (TensorProduct.map LinearMap.id (LinearMap.flip (H_dR_cup sY hY r q₂) w) v))
          p (q₁ + q₂) ⟨rfl⟩ = 0 :=
        HdRTensor.proj_single_ne sX hX sY hY (show p + (q₁ + q₂) = a.1 + (r + q₂) by omega)
          hne'.symm _
      rw [hproj0, map_zero, map_zero]
    exact hzero (p + q₁ - a.1) (by omega) _

/-- Nonvanishing of `kunnethPushforward (z ⌣ π₂^* w)` implies nonvanishing of the `(p, q₁)`
Künneth component of `z` (and hence `z ≠ 0`)! -/
lemma HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero (D : KProdData sX sY sP)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hP : Nonempty (FinAffineCover P)) (p q₁ q₂ d : ℕ) (hq : q₁ + q₂ = d)
    (tr : H_dR sY hY (Int.ofNat d) →ₗ[K] K)
    (z : H_dR sP hP (Int.ofNat (p + q₁))) (w : H_dR sY hY (Int.ofNat q₂))
    (hne : kunnethPushforward D hX hY hP p d tr
        (H_dR_cast sP hP (congrArg Int.ofNat (by omega : (p + q₁) + q₂ = p + d))
          (H_dR_cup sP hP (p + q₁) q₂ z (H_dR_pullback D.h₂ hP hY (Int.ofNat q₂) w))) ≠ 0) :
    HdRTensor.proj sX hX sY hY p q₁ rfl ((H_dR_kunnethEquiv D hX hY hP (p + q₁)).symm z) ≠ 0 := by
  intro h0
  apply hne
  rw [kunnethPushforward_cup_pullback_eq D hX hY hP p q₁ q₂ d hq tr z w, h0, map_zero, map_zero]

end PushforwardProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethPushforwardBundle.{u} where
  H_dR_kunnethMap_single_tmul := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP p q u v =>
    HodgeComputer.CechDeRham.H_dR_kunnethMap_single_tmul.{u} D hX hY hP p q u v
  H_dR_kunnethMap_cast := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP {_ _} h z =>
    HodgeComputer.CechDeRham.H_dR_kunnethMap_cast.{u} D hX hY hP h z
  kunnethPushforward_natural_left := fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F hFY hX' hP' hX hY hP p d tr z =>
    HodgeComputer.CechDeRham.kunnethPushforward_natural_left.{u} F hFY hX' hP' hX hY hP p d tr z
  H_dR_cup_kunneth_single_pullback := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP p' q' q₂ t w =>
    HodgeComputer.CechDeRham.H_dR_cup_kunneth_single_pullback.{u} D hX hY hP p' q' q₂ t w
  kunnethPushforward_cup_pullback := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP p q₁ q₂ d hq tr u v w =>
    HodgeComputer.CechDeRham.kunnethPushforward_cup_pullback.{u} D hX hY hP p q₁ q₂ d hq tr u v w
  kunnethPushforward_cup_pullback_eq := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP p q₁ q₂ d hq tr z w =>
    HodgeComputer.CechDeRham.kunnethPushforward_cup_pullback_eq.{u} D hX hY hP p q₁ q₂ d hq tr z w
  HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero :=
    fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP p q₁ q₂ d hq tr z w hne =>
      HodgeComputer.CechDeRham.HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero.{u}
        D hX hY hP p q₁ q₂ d hq tr z w hne
