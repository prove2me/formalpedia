-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedKernelLaplaceAssembly
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:24.372942+00:00
-- url     : https://prove2.me/submissions/8398fa4e-b7b3-4b51-9074-53eac7a2e2ce

import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_54.hex_73.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_product
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed

open MeasureTheory Set AvramDividend.Classical
noncomputable section

theorem solution (J V F D A : ℝ → ℝ) (d δ C β : ℝ)
    (hcontJ : ContinuousOn (fun x => ∫ s in Ioc (0 : ℝ) x, J s * V (x-s)) (Ici 0))
    (hcontD : ContinuousOn (fun x => ∫ s in Ioc (0 : ℝ) x, D s * V (x-s)) (Ici 0))
    (hcontV : ContinuousOn V (Ici 0)) (hcontF : ContinuousOn F (Ici 0))
    (hL : ∀ θ : ℝ, β < θ →
      let E : ℝ → ℝ := fun z => Real.exp (-(θ*z))
      let L : (ℝ → ℝ) → ℝ := fun G => ∫ s in Ioi (0 : ℝ), E s * G s
      (∀ G ∈ ({J,V,F,D} : Set (ℝ → ℝ)), IntegrableOn (fun s => E s*G s) (Ioi 0)) ∧
      A θ - δ*θ ≠ 0 ∧ L V = (A θ - δ*θ)⁻¹ ∧
      L J = d*C-A θ*L F ∧ L D = θ*L F-C)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ s in Ioc (0 : ℝ) x, J s * V (x-s)) =
      (d-δ)*C*V x - F x - δ*(∫ s in Ioc (0 : ℝ) x, D s * V (x-s)) := by
  let K (G : ℝ → ℝ) (z : ℝ) := ∫ s in Ioc (0 : ℝ) z, G s * V (z-s)
  let R (z : ℝ) := (d-δ)*C*V z - F z - δ*K D z
  have hCR : ContinuousOn R (Ici 0) :=
    ((continuousOn_const.mul hcontV).sub hcontF).sub (continuousOn_const.mul hcontD)
  have hC : EqOn (K J) R (Ioi (0 : ℝ)) := by
    apply continuousOn_Ioi_eq_of_laplace_eq_signed _ _ β
      (hcontJ.mono Ioi_subset_Ici_self) (hCR.mono Ioi_subset_Ici_self)
    intro θ hθ
    obtain ⟨hi,hA,hV,hJ,hD⟩ := hL θ hθ
    let E := fun z : ℝ => Real.exp (-(θ*z))
    have hIJ := hi J (by simp)
    have hIV := hi V (by simp)
    have hIF := hi F (by simp)
    have hID := hi D (by simp)
    have hKJ := positive_causal_convolution_laplace_integrable J V θ hIJ hIV
    have hKD := positive_causal_convolution_laplace_integrable D V θ hID hIV
    have hEq (z : ℝ) : Real.exp (-θ*z) = E z := by simp [E,neg_mul]
    simp_rw [hEq]
    have hR : (fun z => E z * R z) =
        (fun z => ((d-δ)*C) * (E z*V z) - E z*F z - δ*(E z*K D z)) := by
      funext z
      dsimp [R]
      ring
    rw [hR]
    refine ⟨hKJ,((hIV.const_mul _).sub hIF).sub (hKD.const_mul _),?_⟩
    have hdC : IntegrableOn (fun z => ((d-δ)*C)*(E z*V z)) (Ioi 0) :=
      hIV.const_mul _
    have hdD : IntegrableOn (fun z => δ*(E z*K D z)) (Ioi 0) :=
      hKD.const_mul _
    have hSub₁ :
        (∫ z in Ioi (0 : ℝ), ((d-δ)*C)*(E z*V z)-E z*F z-δ*(E z*K D z)) =
        (∫ z in Ioi (0 : ℝ), ((d-δ)*C)*(E z*V z)-E z*F z) -
          (∫ z in Ioi (0 : ℝ), δ*(E z*K D z)) := integral_sub (hdC.sub hIF) hdD
    have hSub₂ :
        (∫ z in Ioi (0 : ℝ), ((d-δ)*C)*(E z*V z)-E z*F z) =
        (∫ z in Ioi (0 : ℝ), ((d-δ)*C)*(E z*V z)) -
          (∫ z in Ioi (0 : ℝ), E z*F z) := integral_sub hdC hIF
    rw [hSub₁,hSub₂,integral_const_mul,integral_const_mul]
    have hProd (G : ℝ → ℝ) (hIG : IntegrableOn (fun z => E z*G z) (Ioi 0)) :
        (∫ z in Ioi (0 : ℝ), E z*K G z) =
        (∫ z in Ioi (0 : ℝ), E z*G z)*(∫ z in Ioi (0 : ℝ), E z*V z) :=
      positive_causal_convolution_laplace_product G V θ hIG hIV
    change (∫ z in Ioi (0 : ℝ), E z*J z) = d*C-A θ*(∫ z in Ioi (0 : ℝ), E z*F z) at hJ
    change (∫ z in Ioi (0 : ℝ), E z*D z) = θ*(∫ z in Ioi (0 : ℝ), E z*F z)-C at hD
    change (∫ z in Ioi (0 : ℝ), E z*V z) = (A θ-δ*θ)⁻¹ at hV
    rw [hProd J hIJ,hProd D hID,hJ,hD,hV]
    field_simp
    <;> ring
  have hCi : closure (Ioi (0 : ℝ)) = Ici 0 := closure_Ioi _
  exact hC.of_subset_closure hcontJ hCR Ioi_subset_Ici_self (by rw [hCi]) hx
