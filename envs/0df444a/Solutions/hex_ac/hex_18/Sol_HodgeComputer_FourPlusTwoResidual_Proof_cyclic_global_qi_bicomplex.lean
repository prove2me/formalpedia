-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_bicomplex
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:19:10.514831+00:00
-- url     : https://prove2.me/submissions/03f73ccd-781f-4151-85ac-e3dac9d4b685

import Definitions.hex_2d.hex_03.Def_HodgeComputerFPT_Cyclic_EigenBicomplexHelper
import Definitions.hex_21.hex_52.Def_HodgeComputerFPT_Cyclic_W16Helper
import Definitions.hex_30.hex_7c.Def_HodgeComputerFPT_Cyclic_SmoothCoordAPI
import Theorems.hex_96.hex_e2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_global_qi_chart

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section GlobalQIBicomplexProof

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}
variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

private lemma resOpenTHW16_local_eigen_isQuasiIso (q : ℕ) (α : Fin (q + 1) → Fin 16) :
    let ω1_loc := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (smoothCover16T_inter_le_omega_preimage hS ζ hζ α)
    let ω2_loc := secPullback (omegaTH_comp_sTH hS ζ hζ)
      (smoothCover16TH_inter_le_omega_preimage hS ζ hζ α)
    let j_loc := secPullback (f := (openTH hS.isHomog).ι) rfl
      (smoothCover16TH_inter_le_j_preimage hS α)
    ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
        (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
      (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
        (deRhamComplexMap j_loc) hchain ζ).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_chart.{u}.resOpenTHW16_local_eigen_isQuasiIso hS ζ hζ q α

private def eigenCechBicomplexMap {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i)
    (hωj_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)).comp
        (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) =
      (secPullback hjs (opensInter_le_preimage V U j ρ hj α)).comp
        (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))))
    (μ : K) :
    KBicomplexMap (eigenCechBicomplex hωYs U ρ hωY μ) (eigenCechBicomplex hωXs V id hωX μ) where
  f p q :=
    { toFun := fun c α => ⟨deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p (c α).1,
        (mem_deRhamEigenSub_iff _ μ p _).mpr (by
          have h := (mem_deRhamEigenSub_iff _ μ p (c α).1).mp (c α).2
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hωj_loc q α, deRhamMap_comp,
              LinearMap.comp_apply, h, map_smul])⟩
      map_add' := fun _ _ => by funext α; exact Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => by funext α; exact Subtype.ext (map_smul _ _ _) }
  commH p q := LinearMap.ext fun c => by
    funext α; exact Subtype.ext (deRhamMap_diff (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p (c α).1).symm
  commV p q := LinearMap.ext fun c => by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamMap (secRes sX _) p
        (deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj (α ∘ k.succAbove))) p (c (α ∘ k.succAbove)).1) =
      deRhamMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) p
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamMap (secRes sY _) p (c (α ∘ k.succAbove)).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul]; congr 1
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← LinearMap.comp_apply, ← deRhamMap_comp]
    congr 1
    rw [secRes_comp_secPullback, secPullback_comp_secRes]

private def eigenCechIsoLeft {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K) :
    KChainMap (eigenComplex (cechDeRhamComplex sY U) (pullbackChainMap hωYs U U id hωY) μ)
      (eigenCechBicomplex hωYs U ρ hωY μ).tot where
  f n := match n with
    | Int.ofNat m' =>
      { toFun := fun ⟨c, hc⟩ p q h α => ⟨c p q h (ρ ∘ α), (mem_deRhamEigenSub_iff _ μ p _).mpr
          (congrFun (congrFun (congrFun (congrFun ((mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') c).mp hc) p) q) h) (ρ ∘ α))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m' => LinearMap.ext fun ⟨c, hc⟩ => by funext p q h α; apply Subtype.ext; cases p <;> cases q <;> rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => by funext p q h α; exact Subtype.ext rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private def eigenCechIsoRight {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {ωX : X ⟶ X} (hωXs : ωX ≫ sX = sX) (V : FinAffineCover X)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i) (μ : K) :
    KChainMap (eigenCechBicomplex hωXs V id hωX μ).tot
      (eigenComplex (cechDeRhamComplex sX V) (pullbackChainMap hωXs V V id hωX) μ) where
  f n := match n with
    | Int.ofNat m' =>
      { toFun := fun c => ⟨fun p q h α => (c p q h α).1, (mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') _).mpr (by
          funext p q h α; exact (mem_deRhamEigenSub_iff _ μ p _).mp (c p q h α).2)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m' => LinearMap.ext fun c => Subtype.ext (by funext p q h α; cases p <;> cases q <;> rfl)
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl

private def piKComplex {ι : Type} (C : ι → KComplex.{u, u} K) : KComplex.{u, u} K where
  obj n := ∀ i, (C i).obj n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d n :=
    { toFun := fun c i => (C i).d n (c i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  d_comp_d n := LinearMap.ext fun c => funext fun i => (C i).d_d n (c i)

omit [CharZero K] in
private lemma piKComplex_dEq {ι : Type} (C : ι → KComplex.{u, u} K) {m n : ℤ} (h : m + 1 = n)
    (w : (piKComplex C).obj m) (i : ι) :
    (piKComplex C).dEq h w i = (C i).dEq h (w i) := by
  subst h; rfl

private def piKChainMap {ι : Type} {C D : ι → KComplex.{u, u} K}
    (φ : ∀ i, KChainMap (C i) (D i)) : KChainMap (piKComplex C) (piKComplex D) where
  f n :=
    { toFun := fun c i => (φ i).f n (c i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  comm n := LinearMap.ext fun c => funext fun i => (φ i).comm_apply n (c i)

omit [CharZero K] in
private lemma piKChainMap_isQuasiIso {ι : Type} {C D : ι → KComplex.{u, u} K}
    (φ : ∀ i, KChainMap (C i) (D i)) (hφ : ∀ i, (φ i).IsQuasiIso) :
    (piKChainMap φ).IsQuasiIso := by
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨⟨cx, hcx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨⟨cy, hcy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcx' : (piKComplex C).d n cx = 0 := LinearMap.mem_ker.mp hcx
    have hcy' : (piKComplex C).d n cy = 0 := LinearMap.mem_ker.mp hcy
    change (piKComplex C).mkH n cx hcx' = (piKComplex C).mkH n cy hcy'
    rw [KComplex.mkH_eq_mkH_iff]
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx') =
      (piKChainMap φ).mapH n ((piKComplex C).mkH n cy hcy') at hxy
    rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hxy
    obtain ⟨w, hw⟩ := hxy
    have hα : ∀ i, ∃ wi : (C i).obj (n - 1), (C i).dEq (sub_add_cancel n 1) wi = cx i - cy i := fun i => by
      have hcx_i : (C i).d n (cx i) = 0 := congrFun hcx' i
      have hcy_i : (C i).d n (cy i) = 0 := congrFun hcy' i
      have hmap_eq : (φ i).mapH n ((C i).mkH n (cx i) hcx_i) = (φ i).mapH n ((C i).mkH n (cy i) hcy_i) := by
        rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
        exact ⟨w i, (piKComplex_dEq D (sub_add_cancel n 1) w i).symm.trans (congrFun hw i)⟩
      exact (KComplex.mkH_eq_mkH_iff (C i) n (cx i) (cy i) hcx_i hcy_i).mp ((hφ i n).1 hmap_eq)
    exact ⟨fun i => (hα i).choose, funext fun i => (piKComplex_dEq C (sub_add_cancel n 1) _ i).trans (hα i).choose_spec⟩
  · obtain ⟨⟨cz, hcz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hcz' : (piKComplex D).d n cz = 0 := LinearMap.mem_ker.mp hcz
    have hα : ∀ i, ∃ (xi : (C i).obj n), (C i).d n xi = 0 ∧
        ∃ (wi : (D i).obj (n - 1)), (D i).dEq (sub_add_cancel n 1) wi = (φ i).f n xi - cz i := fun i => by
      have hcz_i : (D i).d n (cz i) = 0 := congrFun hcz' i
      obtain ⟨cls, hcls⟩ := (hφ i n).2 ((D i).mkH n (cz i) hcz_i)
      obtain ⟨⟨xi, hxi⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ cls
      have hxi' : (C i).d n xi = 0 := LinearMap.mem_ker.mp hxi
      change (φ i).mapH n ((C i).mkH n xi hxi') = (D i).mkH n (cz i) hcz_i at hcls
      rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff] at hcls
      obtain ⟨wi, hwi⟩ := hcls
      exact ⟨xi, hxi', wi, hwi⟩
    let cx : (piKComplex C).obj n := fun i => (hα i).choose
    have hcx : (piKComplex C).d n cx = 0 := funext fun i => (hα i).choose_spec.1
    refine ⟨(piKComplex C).mkH n cx hcx, ?_⟩
    change (piKChainMap φ).mapH n ((piKComplex C).mkH n cx hcx) = (piKComplex D).mkH n cz hcz'
    rw [KChainMap.mapH_mkH, KComplex.mkH_eq_mkH_iff]
    exact ⟨fun i => (hα i).choose_spec.2.choose,
      funext fun i => (piKComplex_dEq D (sub_add_cancel n 1) _ i).trans (hα i).choose_spec.2.choose_spec⟩

omit [CharZero K] in
private lemma pullbackChainMap_eigen_isQuasiIso {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : X ⟶ Y} {ωY : Y ⟶ Y} {ωX : X ⟶ X}
    (hjs : j ≫ sY = sX) (hωYs : ωY ≫ sY = sY) (hωXs : ωX ≫ sX = sX)
    (hωj : ωX ≫ j = j ≫ ωY)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (ρInv : Fin U.m → Fin V.m)
    (hleft : ∀ i, ρInv (ρ i) = i) (hright : ∀ j, ρ (ρInv j) = j)
    (hj : ∀ i : Fin V.m, V.open_ i ≤ j ⁻¹ᵁ U.open_ (ρ i))
    (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i)
    (hωX : ∀ i : Fin V.m, V.open_ i ≤ ωX ⁻¹ᵁ V.open_ i)
    (μ : K)
    (hcomm : (pullbackChainMap hωXs V V id hωX).comp (pullbackChainMap hjs V U ρ hj) =
      (pullbackChainMap hjs V U ρ hj).comp (pullbackChainMap hωYs U U id hωY))
    (hloc_qis : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      let ω1_loc := secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))
      let ω2_loc := secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)
      let j_loc := secPullback hjs (opensInter_le_preimage V U j ρ hj α)
      ∀ hchain : (deRhamComplexMap ω2_loc).comp (deRhamComplexMap j_loc) =
          (deRhamComplexMap j_loc).comp (deRhamComplexMap ω1_loc),
        (eigenChainMap (ωC := deRhamComplexMap ω1_loc) (ωD := deRhamComplexMap ω2_loc)
          (deRhamComplexMap j_loc) hchain μ).IsQuasiIso) :
    (eigenChainMap
      (ωC := pullbackChainMap hωYs U U id hωY)
      (ωD := pullbackChainMap hωXs V V id hωX)
      (pullbackChainMap hjs V U ρ hj) hcomm μ).IsQuasiIso := by
  have hωj_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)).comp
        (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) =
      (secPullback hjs (opensInter_le_preimage V U j ρ hj α)).comp
        (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) := fun q α => by
    ext x
    have h1 := congrArg (fun φ => φ x) (secPullback_comp hωXs hjs
      (opensInter_le_preimage V V ωX id hωX α) (opensInter_le_preimage V U j ρ hj α))
    have h2 := congrArg (fun φ => φ x) (secPullback_comp hjs hωYs
      (opensInter_le_preimage V U j ρ hj α) (opensInter_le_preimage U U ωY id hωY (ρ ∘ α)))
    rw [h1, h2]
    have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
        (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
        secPullback hsf hle_f x = secPullback hsg hle_g x := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr hωj _ _ _ _
  have hωj_chain : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m),
      (deRhamComplexMap (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α))).comp
        (deRhamComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α))) =
      (deRhamComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α))).comp
        (deRhamComplexMap (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α)))) := fun q α => by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      change (deRhamMap _ p).comp (deRhamMap _ p) = (deRhamMap _ p).comp (deRhamMap _ p)
      rw [← deRhamMap_comp, ← deRhamMap_comp, hωj_loc q α]
  let B1 := eigenCechBicomplex hωYs U ρ hωY μ
  let B2 := eigenCechBicomplex hωXs V id hωX μ
  let Φ := eigenCechBicomplexMap hjs hωYs hωXs U V ρ hj hωY hωX hωj_loc μ
  have hrow_qis : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso := fun q => by
    let C1 := fun α : Fin (q + 1) → Fin V.m =>
      deRhamEigenKComplex (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ
    let C2 := fun α : Fin (q + 1) → Fin V.m =>
      deRhamEigenKComplex (secPullback hωXs (opensInter_le_preimage V V ωX id hωX α)) μ
    let φ_loc : ∀ α : Fin (q + 1) → Fin V.m, KChainMap (C1 α) (C2 α) := fun α =>
      deRhamEigenKComplexMap (secPullback hjs (opensInter_le_preimage V U j ρ hj α)) (hωj_loc q α) μ
    have hloc' : ∀ α, (φ_loc α).IsQuasiIso := fun α =>
      deRhamEigenKComplexMap_isQuasiIso _ (hωj_loc q α) μ (hωj_chain q α) (hloc_qis q α (hωj_chain q α))
    let rIso1 : KChainMap (KBicomplexMap.rowComplex B1 q) (piKComplex C1) :=
      { f := fun n => match n with
          | Int.ofNat p =>
            ({ toFun := fun c α => c α, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
              (KBicomplexMap.rowComplex B1 q).obj (Int.ofNat p) →ₗ[K] (piKComplex C1).obj (Int.ofNat p))
          | Int.negSucc _ => 0
        comm := fun n => by
          cases n with
          | ofNat p => exact LinearMap.ext fun _ => rfl
          | negSucc k =>
            cases k with
            | zero => exact LinearMap.ext fun _ => funext fun _ => rfl
            | succ k' =>
              change (piKComplex C1).d (Int.negSucc (k' + 1)) ∘ₗ (0 : _) =
                (0 : _) ∘ₗ (KBicomplexMap.rowComplex B1 q).d (Int.negSucc (k' + 1))
              simp }
    let rIso2 : KChainMap (piKComplex C2) (KBicomplexMap.rowComplex B2 q) :=
      { f := fun n => match n with
          | Int.ofNat p =>
            ({ toFun := fun c α => c α, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
              (piKComplex C2).obj (Int.ofNat p) →ₗ[K] (KBicomplexMap.rowComplex B2 q).obj (Int.ofNat p))
          | Int.negSucc _ => 0
        comm := fun n => match n with
          | Int.ofNat p => LinearMap.ext fun _ => rfl
          | Int.negSucc 0 => LinearMap.ext fun _ => funext fun _ => rfl
          | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
    have hr1 : rIso1.IsQuasiIso := kChainMap_isQuasiIso_of_bijective rIso1 fun n => by
      cases n with
      | negSucc _ =>
        exact ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
          fun z => ⟨PUnit.unit, funext fun α => show (_ : PUnit) = (z α : PUnit) from rfl⟩⟩
      | ofNat p => exact ⟨fun _ _ hxy => hxy, fun z => ⟨z, rfl⟩⟩
    have hr2 : rIso2.IsQuasiIso := kChainMap_isQuasiIso_of_bijective rIso2 fun n => by
      cases n with
      | negSucc _ =>
        exact ⟨fun x y _ => funext fun α => show (x α : PUnit) = (y α : PUnit) from rfl,
          fun z => ⟨fun _ => PUnit.unit, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
      | ofNat p => exact ⟨fun _ _ hxy => hxy, fun z => ⟨z, rfl⟩⟩
    have hrow_fact : Φ.rowMap q = (rIso2.comp (piKChainMap φ_loc)).comp rIso1 := by
      apply KChainMap.ext; intro n; cases n with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat p => exact LinearMap.ext fun _ => rfl
    rw [hrow_fact]
    exact (hr2.comp (piKChainMap_isQuasiIso φ_loc hloc')).comp hr1
  have htot_qis : Φ.totMap.IsQuasiIso := KBicomplexMap.totMap_isQuasiIso_of_row_isQuasiIso Φ hrow_qis
  let iso1 := eigenCechIsoLeft hωYs U ρ hωY μ
  let iso2 := eigenCechIsoRight hωXs V hωX μ
  have hiso1_qis : iso1.IsQuasiIso := kChainMap_isQuasiIso_of_bijective iso1 fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => Subtype.ext (show (x.1 : PUnit) = (y.1 : PUnit) from rfl),
        fun z => ⟨0, show (_ : PUnit) = (z : PUnit) from rfl⟩⟩
    | ofNat m' =>
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        apply Subtype.ext
        let x' : (cechDeRhamBicomplex sY U).totObj m' := x
        let y' : (cechDeRhamBicomplex sY U).totObj m' := y
        change x' = y'
        funext p q h β
        have haux : ∀ (β' : Fin (q + 1) → Fin U.m) (hβ : β' = β),
            x' p q h β' = y' p q h β' → x' p q h β = y' p q h β := by
          intro β' hβ; subst hβ; exact id
        exact haux (ρ ∘ (ρInv ∘ β)) (funext fun k => hright (β k))
          (congrArg Subtype.val (congrFun (congrFun (congrFun (congrFun hxy p) q) h) (ρInv ∘ β)))
      · intro c
        let c' : B1.totObj m' := c
        let c0 : (cechDeRhamBicomplex sY U).totObj m' := fun p q h β =>
          deRhamSecRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm))) p
            (c' p q h (ρInv ∘ β)).1
        have hc0 : (c0 : (cechDeRhamComplex sY U).obj (Int.ofNat m')) ∈
            eigenSubmodule (cechDeRhamComplex sY U) (pullbackChainMap hωYs U U id hωY) μ (Int.ofNat m') := by
          refine (mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') _).mpr ?_
          funext p q h β
          dsimp only [c0]
          let v : deRhamModule K (Sec sY (U.inter (ρ ∘ (ρInv ∘ β)))) p := (c' p q h (ρInv ∘ β)).1
          change deRhamMap (secPullback hωYs _) p (deRhamMap (secRes sY _) p v) =
            μ • deRhamMap (secRes sY _) p v
          have hcomm_res : (secPullback hωYs (opensInter_le_preimage U U ωY id hωY β)).comp
              (secRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm)))) =
              (secRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm)))).comp
                (secPullback hωYs (opensInter_le_preimage U U ωY id hωY (ρ ∘ (ρInv ∘ β)))) := by
            rw [secPullback_comp_secRes, secRes_comp_secPullback]
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomm_res, deRhamMap_comp, LinearMap.comp_apply]
          have hce := (mem_deRhamEigenSub_iff _ μ p v).mp (c' p q h (ρInv ∘ β)).2
          rw [hce, map_smul]
        refine ⟨⟨c0, hc0⟩, ?_⟩
        funext p q h α
        apply Subtype.ext
        dsimp only [iso1, eigenCechIsoLeft, c0]
        have hres_eq : ∀ (α₁ α₂ : Fin (q + 1) → Fin V.m) (hα : α₁ = α₂)
            (hle : U.inter (ρ ∘ α₂) ≤ U.inter (ρ ∘ α₁)),
            deRhamSecRes sY hle p (c' p q h α₁).1 = (c' p q h α₂).1 := by
          intro α₁ α₂ hα; subst hα; intro hle; exact LinearMap.congr_fun (deRhamSecRes_id sY _ p) _
        exact hres_eq (ρInv ∘ (ρ ∘ α)) α (funext fun k => hleft (α k)) _
  have hiso2_qis : iso2.IsQuasiIso := kChainMap_isQuasiIso_of_bijective iso2 fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun z => ⟨(PUnit.unit : PUnit), Subtype.ext (show (_ : PUnit) = (z.1 : PUnit) from rfl)⟩⟩
    | ofNat m' =>
      refine ⟨fun x y hxy => funext fun p => funext fun q => funext fun h => funext fun α =>
        Subtype.ext (congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val hxy) p) q) h) α),
        fun ⟨c, hc⟩ => ⟨fun p q h α => ⟨c p q h α, (mem_deRhamEigenSub_iff _ μ p _).mpr
          (congrFun (congrFun (congrFun (congrFun ((mem_eigenSubmodule_iff _ _ μ (Int.ofNat m') c).mp hc) p) q) h) α)⟩,
          Subtype.ext rfl⟩⟩
  have hfact : eigenChainMap (ωC := pullbackChainMap hωYs U U id hωY) (ωD := pullbackChainMap hωXs V V id hωX)
      (pullbackChainMap hjs V U ρ hj) hcomm μ = (iso2.comp Φ.totMap).comp iso1 := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => Subtype.ext rfl
    | ofNat m' => exact LinearMap.ext fun _ => Subtype.ext rfl
  rw [hfact]
  exact (hiso2_qis.comp htot_qis).comp hiso1_qis

omit [CharZero K] in
private lemma eigenChainMap_isQuasiIso_congr {C D : KComplex.{u, u} K}
    {ωC₁ ωC₂ : KChainMap C C} {ωD₁ ωD₂ : KChainMap D D}
    {f₁ f₂ : KChainMap C D}
    (hωC : ωC₁ = ωC₂) (hωD : ωD₁ = ωD₂) (hf : f₁ = f₂)
    {h1 : ωD₁.comp f₁ = f₁.comp ωC₁} {h2 : ωD₂.comp f₂ = f₂.comp ωC₂} {μ : K}
    (hqis : (eigenChainMap (ωC := ωC₁) (ωD := ωD₁) f₁ h1 μ).IsQuasiIso) :
    (eigenChainMap (ωC := ωC₂) (ωD := ωD₂) f₂ h2 μ).IsQuasiIso := by
  subst hωC; subst hωD; subst hf; exact hqis

/-- **Core Local-to-Global Theorem:**
On the 16-open cover `W_16`, the restriction map `j^* : C•(W_16^T, Ω•)[ζ] → C•(W_16^{TH}, Ω•)[ζ]`
is a **QUASI-ISOMORPHISM** (from `affine_cyclic_pole_isQuasiIso` + `totMap_isQuasiIso_of_row_isQuasiIso`)! -/
theorem resOpenTHW16_eigen_isQuasiIso :
    (eigenChainMap (ωC := omegaW16ChainMap hS ζ hζ) (ωD := omegaW16THChainMap hS ζ hζ)
      (resOpenTHW16ChainMap hS) (resOpenTHW16_comm_omega hS ζ hζ) ζ).IsQuasiIso :=
  eigenChainMap_isQuasiIso_congr
    (show pullbackChainMap (omegaTK_comp_sT K H hS.isHomog ζ hζ) (smoothCover16T hS)
        (smoothCover16T hS) id (smoothCover16T_le_omega_preimage hS ζ hζ) =
        omegaW16ChainMap hS ζ hζ from rfl)
    (show pullbackChainMap (omegaTH_comp_sTH hS ζ hζ) (smoothCover16TH hS)
        (smoothCover16TH hS) id (smoothCover16TH_le_omega_preimage hS ζ hζ) =
        omegaW16THChainMap hS ζ hζ from rfl)
    (show pullbackChainMap (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
        (smoothCover16TH hS) (smoothCover16T hS) id (fun _ => le_refl _) =
        resOpenTHW16ChainMap hS from rfl)
    (pullbackChainMap_eigen_isQuasiIso (sX := sTH hS.isHomog) (j := (openTH hS.isHomog).ι) rfl
      (omegaTK_comp_sT K H hS.isHomog ζ hζ) (omegaTH_comp_sTH hS ζ hζ)
      (omegaTH_comp_ι hS ζ hζ)
      (smoothCover16T hS) (smoothCover16TH hS) id id (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_refl _) (smoothCover16T_le_omega_preimage hS ζ hζ)
      (smoothCover16TH_le_omega_preimage hS ζ hζ) ζ (resOpenTHW16_comm_omega hS ζ hζ)
      (fun q α => resOpenTHW16_local_eigen_isQuasiIso hS ζ hζ q α))

end GlobalQIBicomplexProof

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.ResOpenTHGlobalQIProp.{u} where
  resOpenTHW16_eigen_isQuasiIso := @FptCyclicHomotopy.resOpenTHW16_eigen_isQuasiIso.{u}
