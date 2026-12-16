-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_graphDbarJet_param
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:53:02.405899+00:00
-- url     : https://prove2.me/submissions/91c31bd3-f040-4043-9805-0b5ac5604207

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Prod



set_option autoImplicit false

namespace FiniteEnergyPlane

open Set Metric
open scoped ContDiff

noncomputable section

namespace CBRSM

abbrev L1 := ℂ [×1]→L[ℝ] ℂ
abbrev L2 := ℂ [×2]→L[ℝ] ℂ

lemma infty_add_one_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact le_of_eq rfl

lemma curryLeft_contDiff {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] :
    ContDiff 𝕜 ∞ ⇑(continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin 2 => E) G) :=
  LinearIsometryEquiv.contDiff _

lemma clm_prod_contDiff {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] :
    ContDiff 𝕜 ∞ (fun AB : (E →L[𝕜] F) × (E →L[𝕜] G) => AB.1.prod AB.2) := by
  have h := (ContinuousLinearMap.prodₗᵢ (𝕜 := 𝕜) (E := E) (F := F) (G := G) 𝕜).contDiff (n := ∞)
  exact h

lemma cylWeight_contDiffAt (Γ₀ : Finset ℂ) {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (cylWeight Γ₀) z := by
  unfold cylWeight
  refine contDiffAt_prod fun w hw => ?_
  have hne : z - w ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hz hw)
  exact (contDiffAt_norm ℝ hne).comp z (contDiffAt_id.sub contDiffAt_const)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The graph defect as a function of the parameter and the point. -/
lemma graphDbarPoint_contDiffAt (Φ : ℂ × ℂ → V 1) (W : Set (ℂ × ℂ)) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hbij : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ q))
    (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ O))
    (hΦO : ∀ q ∈ W, Φ q ∈ O) (q : Λ × (ℂ × ℂ × L1)) (hq : (q.2.1, q.2.2.1) ∈ W) :
    ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => graphDbarPoint Φ (Jt q.1) q.2) q := by
  have hπ : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => (q.2.1, q.2.2.1)) q := by fun_prop
  have hΦa : ContDiffAt ℝ ∞ Φ (q.2.1, q.2.2.1) := hΦ.contDiffAt (hW.mem_nhds hq)
  have hDa : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (q.2.1, q.2.2.1) :=
    ((hΦ.fderiv_of_isOpen hW infty_add_one_le).contDiffAt (hW.mem_nhds hq))
  have hD : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => fderiv ℝ Φ (q.2.1, q.2.2.1)) q :=
    hDa.comp q hπ
  have hinvb : (fderiv ℝ Φ (q.2.1, q.2.2.1)).IsInvertible := by
    have hb := hbij _ hq
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ (q.2.1, q.2.2.1))
      (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hinv : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) =>
      (fderiv ℝ Φ (q.2.1, q.2.2.1)).inverse) q := by
    have h0 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ Φ (q.2.1, q.2.2.1)) :=
      hinvb.contDiffAt_map_inverse
    exact h0.comp q hD
  have hJa : ContDiffAt ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (q.1, Φ (q.2.1, q.2.2.1)) :=
    hJt.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hΦO _ hq⟩)
  have hΦq : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => Φ (q.2.1, q.2.2.1)) q := hΦa.comp q hπ
  have hJ : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => Jt q.1 (Φ (q.2.1, q.2.2.1))) q := by
    have h1 : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) => (q.1, Φ (q.2.1, q.2.2.1))) q :=
      contDiffAt_fst.prodMk hΦq
    exact hJa.comp q h1
  have hP1 : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2.2) q :=
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).contDiff.contDiffAt.comp q (by fun_prop)
  have hv : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) =>
      fderiv ℝ Φ (q.2.1, q.2.2.1) (1, continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2.2 1)) q :=
    hD.clm_apply (contDiffAt_const.prodMk (hP1.clm_apply contDiffAt_const))
  have hy : ContDiffAt ℝ ∞ (fun q : Λ × (ℂ × ℂ × L1) =>
      (fderiv ℝ Φ (q.2.1, q.2.2.1)).inverse (Jt q.1 (Φ (q.2.1, q.2.2.1))
        (fderiv ℝ Φ (q.2.1, q.2.2.1) (1, continuousMultilinearCurryFin1 ℝ ℂ ℂ q.2.2.2 1)))) q :=
    hinv.clm_apply (hJ.clm_apply hv)
  exact hy.snd.sub (hP1.clm_apply hy.fst)

theorem contDiffOn_graphDbarJet_param_aux {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Φ : ℂ × ℂ → V 1) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hbij : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ q))
    (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ O))
    (hΦO : ∀ q ∈ W, Φ q ∈ O) (Γ₀ : Finset ℂ) :
    ContDiffOn ℝ ∞ (fun x : Λ × ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jt x.1) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | (x.2.1, x.2.2.1) ∈ W ∧ x.2.1 ∉ (Γ₀ : Set ℂ)} := by
  rintro x ⟨hxW, hxΓ⟩
  refine ContDiffAt.contDiffWithinAt ?_
  -- the graph defect and its derivative in `(z, b, P)`
  have hWo : IsOpen {u : ℂ × ℂ × L1 | (u.1, u.2.1) ∈ W} := hW.preimage (by fun_prop)
  have hG2 : ContDiffAt ℝ ∞ (Function.uncurry fun (x' : Λ × ℂ × ℂ × L1 × L2) (u : ℂ × ℂ × L1) =>
      graphDbarPoint Φ (Jt x'.1) u) (x, (x.2.1, x.2.2.1, x.2.2.2.1)) := by
    have := graphDbarPoint_contDiffAt Φ W hW hΦ hbij Jt O hO hJt hΦO
      (x.1, (x.2.1, x.2.2.1, x.2.2.2.1)) hxW
    exact this.comp (x, (x.2.1, x.2.2.1, x.2.2.2.1))
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => (x.2.1, x.2.2.1, x.2.2.2.1)) x := by
    fun_prop
  have hG : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      graphDbarPoint Φ (Jt x.1) (x.2.1, x.2.2.1, x.2.2.2.1)) x := by
    have h1 : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => (x, (x.2.1, x.2.2.1, x.2.2.2.1))) x :=
      contDiffAt_id.prodMk hg
    exact hG2.comp x h1
  have hDG : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      fderiv ℝ (graphDbarPoint Φ (Jt x.1)) (x.2.1, x.2.2.1, x.2.2.2.1)) x :=
    hG2.fderiv (f := fun (x' : Λ × ℂ × ℂ × L1 × L2) (u : ℂ × ℂ × L1) =>
      graphDbarPoint Φ (Jt x'.1) u) hg infty_add_one_le
  -- the weight
  have hw0 : ContDiffAt ℝ ∞ (cylWeight Γ₀) x.2.1 := cylWeight_contDiffAt Γ₀ hxΓ
  have hz : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => x.2.1) x := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => cylWeight Γ₀ x.2.1) x :=
    ContDiffAt.comp (g := cylWeight Γ₀) (f := fun x : Λ × ℂ × ℂ × L1 × L2 => x.2.1) x hw0 hz
  have hdw0 : ContDiffAt ℝ ∞ (fderiv ℝ (cylWeight Γ₀)) x.2.1 := hw0.fderiv_right infty_add_one_le
  have hdw : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => fderiv ℝ (cylWeight Γ₀) x.2.1) x :=
    ContDiffAt.comp (g := fderiv ℝ (cylWeight Γ₀)) (f := fun x : Λ × ℂ × ℂ × L1 × L2 => x.2.1) x hdw0 hz
  -- the curried second-order data
  have hP1 : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ x.2.2.2.1) x :=
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).contDiff.contDiffAt.comp x (by fun_prop)
  have hQ1 : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ x.2.2.2.2) x := by
    have h0 := (curryLeft_contDiff (𝕜 := ℝ) (E := ℂ) (G := ℂ)).contDiffAt (x := x.2.2.2.2)
    have h1 : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 => x.2.2.2.2) x := by fun_prop
    exact h0.comp x h1
  have hpr : ContDiffAt ℝ ∞ (fun x : Λ × ℂ × ℂ × L1 × L2 =>
      (ContinuousLinearMap.id ℝ ℂ).prod ((continuousMultilinearCurryFin1 ℝ ℂ ℂ x.2.2.2.1).prod
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ x.2.2.2.2))) x := by
    have hin := hP1.prodMk hQ1
    have hp2 := (clm_prod_contDiff (𝕜 := ℝ) (E := ℂ) (F := ℂ) (G := L1)).contDiffAt.comp x hin
    have hin2 := (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℂ)).prodMk hp2
    have hp3 := (clm_prod_contDiff (𝕜 := ℝ) (E := ℂ) (F := ℂ) (G := ℂ × L1)).contDiffAt.comp x hin2
    exact hp3
  have hDGc := hDG.clm_comp hpr
  have hsr := hdw.smulRight hG
  have h2 := hsr.add (hw.smul hDGc)
  have h3 := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.contDiff.contDiffAt.comp x h2
  exact (hw.smul hG).prodMk (hw.smul h3)

end CBRSM

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set
open scoped ContDiff

theorem solution {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Φ : ℂ × ℂ → V 1) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hbij : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ q))
    (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ O))
    (hΦO : ∀ q ∈ W, Φ q ∈ O) (Γ₀ : Finset ℂ) :
    ContDiffOn ℝ ∞ (fun x : Λ × ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jt x.1) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | (x.2.1, x.2.2.1) ∈ W ∧ x.2.1 ∉ (Γ₀ : Set ℂ)} :=
  CBRSM.contDiffOn_graphDbarJet_param_aux Φ W hW hΦ hbij Jt O hO hJt hΦO Γ₀
