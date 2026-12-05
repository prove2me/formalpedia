-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.weightedStalkTrace_eq_partitionSum
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:13.521149+00:00
-- url     : https://prove2.me/submissions/b606cbde-405e-41c2-9319-04cf78d02ba7

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.weightedStalkTrace_eq_partitionSum`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

/-- The weighted stalk trace over a partition of the fibre -/
theorem _root_.solution {I : Type*} [Finite I] {J : I → Type*}
    [∀ i, Finite (J i)] (e : (Σ i, J i) ≃ FibPt f s)
    (a : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((smallEtalePushforward f).obj ((smallEtalePullback f).obj F))))
    (b : I → ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F))
    (d : I → ℕ)
    (hw : ∀ i, (∑ᶠ j : J i, fibreWeight f s (e ⟨i, j⟩)) = d i)
    (hb : ∀ i (j : J i), traceComponent f s F (e ⟨i, j⟩) a = b i) :
    weightedStalkTrace f s F (fibreWeight f s) a = ∑ᶠ i, d i • b i := by
  classical
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let : ∀ i, Fintype (J i) := fun _ ↦ Fintype.ofFinite _
  let v (t : FibPt f s) := fibreWeight f s t • traceComponent f s F t a
  have h₁ : weightedStalkTrace f s F (fibreWeight f s) a = ∑ t, v t := by
    rw [weightedStalkTrace, finsum_eq_sum_of_fintype]
    erw [AddCommGrpCat.sum_apply']
    exact Finset.sum_congr rfl (fun t _ ↦ (AddMonoidHom.nsmul_apply _ _ _))
  have h₂ : (∑ t, v t) = ∑ i, ∑ j, v (e ⟨i, j⟩) := by
    exact (Fintype.sum_equiv e (fun u ↦ v (e u)) v (fun _ ↦ rfl)).symm.trans
      (Fintype.sum_sigma (fun u : Σ i, J i ↦ v (e u)))
  rw [h₁, h₂, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hwi := hw i
  rw [finsum_eq_sum_of_fintype] at hwi
  simp only [v, hb]
  rw [← Finset.sum_smul, hwi]

end WeilConjectures.Etale.TraceFlat
end

end
