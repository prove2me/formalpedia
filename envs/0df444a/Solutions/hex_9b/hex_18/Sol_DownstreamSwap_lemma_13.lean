-- Prove2me | solution 1 for DownstreamSwap.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:41:10.923395+00:00
-- url     : https://prove2.me/submissions/bec446a9-05fa-4a2f-8a34-b9bfdfbbeb8a

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Theorems.hex_9e.hex_c9.Thm_KannanLattice_John_john_ellipsoid
open DownstreamSwap
private abbrev V (d : ℕ) := Fin d → ℝ

private lemma affine_slope_bound {d : ℕ} {C : Set (V d)} {f : V d → ℝ} (hf : IsAffineOn C f)
    (hb : ∀ x ∈ C, f x ∈ Set.Icc (0:ℝ) 1) {x y p q : V d}
    (hx : x ∈ C) (hy : y ∈ C) (hp : p ∈ C) (hq : q ∈ C)
    (t : ℝ) (ht : 0 ≤ t) (h : x-y=t • (p-q)) : |f x - f y| ≤ t := by
  let a := 1/(1+t)
  have hap : 0 < a := by dsimp [a]; positivity
  have hau : a ≤ 1 := (div_le_one (by linarith : 0<1+t)).mpr (by linarith)
  have h1 : 1-a = a*t := by dsimp [a]; field_simp; ring
  have h2 : a • x + (1-a) • q = a • y + (1-a) • p := by
    simp only [h1,mul_smul,← smul_add]
    congr 1
    rw [smul_sub] at h
    exact eq_of_sub_eq_zero (by rw [show x+t • q-(y+t • p) = (x-y)-(t • p-t • q) by abel,h,sub_self])
  have hh := congrArg f h2
  rw [hf _ hx _ hq _ hap.le hau,hf _ hy _ hp _ hap.le hau,h1] at hh
  have he : f x - f y = t*(f p-f q) := by
    apply (mul_right_inj' hap.ne').mp
    linarith only [hh]
  rw [he,abs_mul,abs_of_nonneg ht]
  have hf' : |f p-f q| ≤ 1 := abs_le.mpr ⟨by linarith [(hb p hp).1,(hb q hq).2],by linarith [(hb p hp).2,(hb q hq).1]⟩
  simpa using mul_le_mul_of_nonneg_left hf' ht

private lemma four (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * ‖x.ofLp‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (g := fun _ => ‖x.ofLp‖^2)
    (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm x.ofLp i))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,Real.sq_sqrt (by positivity)]
  simpa using h

private lemma cube_slope (d : ℕ) {f : V d → ℝ} (hf : IsAffineOn (cube d) f)
    (hb : ∀ x ∈ cube d, f x ∈ Set.Icc (0:ℝ) 1) {x y : V d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f x - f y| ≤ 1 * ‖x-y‖ := by
  rw [one_mul]
  by_cases h : x = y
  · simp [h]
  let t := ‖x-y‖
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let p (j : Fin d) := (1+(x j-y j)/t)/2
  let q (j : Fin d) := (1-(x j-y j)/t)/2
  have hbnd (j : Fin d) : |(x j - y j)/t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht,div_le_one ht]
    exact norm_le_pi_norm (x-y) j
  apply affine_slope_bound hf hb hx hy (p := p) (q := q) (fun j => ?_) (fun j => ?_) t ht.le
  · ext j
    change x j - y j = t*(p j-q j)
    dsimp [p,q]; field_simp; ring
  · dsimp [p]; constructor <;> linarith [(abs_le.mp (hbnd j)).1,(abs_le.mp (hbnd j)).2]
  · dsimp [q]; constructor <;> linarith [(abs_le.mp (hbnd j)).1,(abs_le.mp (hbnd j)).2]

private lemma extendAuto {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (A : S ≃ₗ[ℝ] S) :
    ∃ B : E ≃ₗ[ℝ] E, ∀ x : S, B x = (A x : E) := by
  obtain ⟨U,hU⟩ := S.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl S U hU
  refine ⟨e.symm.trans ((A.prodCongr (LinearEquiv.refl ℝ U)).trans e),?_⟩
  intro x
  simp [e,Submodule.prodEquivOfIsCompl_symm_apply_left,Submodule.coe_prodEquivOfIsCompl']

theorem solution (d : ℕ) (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C) :
    (∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), Φ '' C ⊆ cube d ∧
      ∀ f : (Fin d → ℝ) → ℝ, IsAffineOn C f → (∀ y ∈ C, f y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ x ∈ Φ '' C, ∀ y ∈ Φ '' C,
          |f (Φ.symm x) - f (Φ.symm y)| ≤ d * Real.sqrt d * ‖x - y‖) ∧
    (∀ f : (Fin d → ℝ) → ℝ, IsAffineOn (cube d) f → (∀ y ∈ cube d, f y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ x ∈ cube d, ∀ y ∈ cube d, |f x - f y| ≤ 1 * ‖x - y‖) := by
  classical
  refine ⟨?_,fun _ hf hb _ hx _ hy => cube_slope d hf hb hx hy⟩
  rcases C.eq_empty_or_nonempty with rfl|hne
  · exact ⟨AffineEquiv.refl _ _, by simp, by simp⟩
  cases d with
  | zero =>
    refine ⟨AffineEquiv.refl _ _, fun x _ i => Fin.elim0 i,?_⟩
    intro f hf hb x hx y hy
    simp [Subsingleton.elim x y]
  | succ n =>
    let d := n+1
    have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
    let E := EuclideanSpace ℝ (Fin d)
    let e : E ≃ₗ[ℝ] V d := WithLp.linearEquiv 2 ℝ (V d)
    let K := e ⁻¹' C
    have hk : IsCompact K := e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hcomp
    have hc : Convex ℝ K := hconv.linear_preimage e.toLinearMap
    obtain ⟨x,hx⟩ := hne
    let o := e.symm x
    have ho : o ∈ K := by simpa [K,o] using hx
    let H := affineSpan ℝ K
    let o' : H := ⟨o,subset_affineSpan _ _ ho⟩
    haveI : Nonempty H := ⟨o'⟩
    let S := H.direction
    let v : S ≃ᵃⁱ[ℝ] H := AffineIsometryEquiv.vaddConst ℝ o'
    let embed (u : S) : E := (u:E)+o
    let K' := embed ⁻¹' K
    have emb : Topology.IsClosedEmbedding (fun z : H => (z : E)) := H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    have hk' : IsCompact K' := v.toHomeomorph.isCompact_preimage.mpr (emb.isCompact_preimage hk)
    have hne' : (interior K').Nonempty := by
      obtain ⟨z,hz⟩ := Set.Nonempty.intrinsicInterior hc (show K.Nonempty from ⟨o,ho⟩)
      obtain ⟨x,hx,-⟩ := mem_intrinsicInterior.mp hz
      refine ⟨v.symm x,?_⟩
      change v.symm x ∈ interior (v.toHomeomorph ⁻¹' ((fun z : H => z.val) ⁻¹' K))
      rw [← v.toHomeomorph.preimage_interior]; simpa using hx
    have hc' : Convex ℝ K' := by
      intro x hx y hy a b ha hb hab
      change a • (x:E) + b • (y:E) + o ∈ K
      have he : a • (x:E) + b • (y:E) + o = a • embed x + b • embed y := by
        dsimp [embed]; rw [smul_add,smul_add]
        conv_lhs => arg 2; rw [← one_smul ℝ o,← hab,add_smul]
        abel
      rw [he]; exact hc hx hy ha hb hab
    obtain ⟨A,c,hin,hout⟩ := KannanLattice.John.john_ellipsoid K' hc' hk' hne'
    obtain ⟨B,hB⟩ := extendAuto S A.symm.toLinearEquiv
    let center := embed c
    let basisMap := (e.symm.trans B).trans e
    let scale := (2*(d:ℝ))⁻¹
    have hs : 0 < scale := by dsimp [scale]; positivity
    let mid : V d := fun _ => 1/2
    let Φ := (((AffineEquiv.vaddConst ℝ (e center)).symm.trans basisMap.toAffineEquiv).trans
      (LinearEquiv.smulOfNeZero ℝ (V d) scale hs.ne').toAffineEquiv).trans (AffineEquiv.vaddConst ℝ mid)
    have hΦ (z : V d) : Φ z = scale • e (B (e.symm z-center))+mid := by
      change scale • e (B (e.symm (z-e center)))+mid = _
      rw [map_sub,e.symm_apply_apply]
    have interiorPoint (u : S) (hu : ‖u‖ ≤ 1) : e (embed (A u+c)) ∈ C := hin u hu
    have represent (z : V d) (hz : z ∈ C) : ∃ w : S, ‖w‖ ≤ d ∧
        e.symm z = (A w : E)+center ∧ Φ z = scale • e (w:E)+mid := by
      have hzin : e.symm z ∈ K := by simpa [K] using hz
      let q : H := ⟨e.symm z,subset_affineSpan _ _ hzin⟩
      let u := v.symm q
      have hu : embed u = e.symm z := congrArg Subtype.val (v.apply_symm_apply q)
      have huK : u ∈ K' := by change embed u ∈ K; rwa [hu]
      let w := A.symm (u-c)
      have he : (A w : E)+center = e.symm z := by
        rw [show A w = u-c from A.apply_symm_apply _]
        dsimp [center,embed]
        rw [← hu]; dsimp [embed]; abel
      have hdim : Module.finrank ℝ S ≤ d := (S.finrank_le).trans_eq (by simp [E])
      refine ⟨w,(hout u huK).trans (by exact_mod_cast hdim),he.symm,?_⟩
      rw [hΦ,← he,add_sub_cancel_right,hB (A w)]
      change scale • e (A.symm (A w) : E)+mid = _
      rw [A.symm_apply_apply]
    refine ⟨Φ,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩ i
      obtain ⟨w,hw,-,he⟩ := represent z hz
      rw [he]
      have hcoord := (PiLp.norm_apply_le (p := 2) (w:E) i).trans hw
      change |e (w:E) i| ≤ d at hcoord
      change scale * e (w:E) i + 1/2 ∈ Set.Icc (0:ℝ) 1
      have he : scale*d = 1/2 := by dsimp [scale]; field_simp
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hcoord).1 hs.le,
        mul_le_mul_of_nonneg_left (abs_le.mp hcoord).2 hs.le]
    · intro f hf hb
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [Φ.symm_apply_apply,Φ.symm_apply_apply]
      obtain ⟨u,-,hu,heu⟩ := represent x hx
      obtain ⟨w,-,hw,hew⟩ := represent y hy
      let t := ‖u-w‖
      by_cases ht : t=0
      · have huw : u=w := sub_eq_zero.mp (norm_eq_zero.mp ht)
        have hxy : x=y := e.symm.injective (by rw [hu,hw,huw])
        simp [hxy]
      have ht' : 0<t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
      let b := t⁻¹ • (u-w)
      have hb' : ‖b‖ ≤ 1 := by
        rw [show ‖b‖ = |t⁻¹| * t from norm_smul _ _, abs_of_pos (inv_pos.mpr ht'),inv_mul_cancel₀ ht]
      have hb'' : t • b = u-w := by simp [b,smul_smul,ht]
      let p := e (embed (A b+c))
      let q := e (embed (A (-b)+c))
      have hxy : x-y = (t/2) • (p-q) := by
        apply e.symm.injective
        simp only [p,q,map_sub,map_smul,e.symm_apply_apply,hu,hw,embed,Submodule.coe_add,
          map_neg,Submodule.coe_neg]
        have hrel := congrArg (fun z : S => (A z : E)) hb''
        simp only [map_smul,map_sub,Submodule.coe_smul_of_tower,Submodule.coe_sub] at hrel
        rw [add_sub_add_right_eq_sub, ← hrel]
        module
      apply (affine_slope_bound hf hb hx hy (interiorPoint b hb') (interiorPoint (-b) (by simpa using hb'))
        (t/2) (by positivity) hxy).trans
      rw [heu,hew,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,← map_sub]
      have hnorm := four d ((u:E)-(w:E))
      change t ≤ Real.sqrt d * ‖e ((u:E)-(w:E))‖ at hnorm
      change t/2 ≤ d*Real.sqrt d*(scale*_)
      have he : (d:ℝ)*scale = 1/2 := by dsimp [scale]; field_simp
      linarith only [hnorm,show (d:ℝ)*Real.sqrt d*(scale*‖e ((u:E)-(w:E))‖) =
        (1/2)*(Real.sqrt d*‖e ((u:E)-(w:E))‖) by rw [← he]; ring]
