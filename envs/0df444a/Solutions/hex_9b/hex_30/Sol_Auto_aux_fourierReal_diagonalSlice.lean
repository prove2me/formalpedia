-- Prove2me | solution 1 for Auto.aux_fourierReal_diagonalSlice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:36:29.344174+00:00
-- url     : https://prove2.me/submissions/20fb53ba-f897-42c2-a1cd-be514923aa97

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_6f.hex_80.Thm_Auto_aux_measurePreserving_diagonalShear
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f : RealPlane → ℝ) (hf : MemW0 f)
    (ξ : ℝ) :
    aux_fourierReal (fun z : ℝ => ∫ p : ℝ, f (z + p, p)) ξ =
      aux_fourierPlane f (ξ, -ξ) := by
  let S : RealPlane → ℝ := fun q => f (aux_diagonalShear q)
  have hS : MemW0 S := by
    change MemW0 (f ∘ (aux_diagonalShear : RealPlane → RealPlane))
    exact Auto.aux_memW0_comp_continuousLinearEquiv hf
      aux_diagonalShear
  have hSint : Integrable S :=
    Auto.aux_memW0_integrable_of_addHaar hS
  let phase : RealPlane → ℂ := fun q => Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * q.1 * ξ))
  have hphase : Continuous phase := by
    dsimp [phase]
    fun_prop
  have hphase_bound : ∀ q : RealPlane, ‖phase q‖ ≤ (1 : ℝ) := by
    intro q
    dsimp [phase]
    rw [Complex.norm_exp]
    norm_num
  let F : RealPlane → ℂ := fun q => (S q : ℂ) * phase q
  have hF : Integrable F :=
    hSint.ofReal.mul_bdd hphase.aestronglyMeasurable (ae_of_all _ hphase_bound)
  let G : RealPlane → ℂ := fun v => (f v : ℂ) * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (v.1 - v.2) * ξ))
  have hFG (q : RealPlane) : F q = G (aux_diagonalShear q) := by
    dsimp [F, S, phase, G, aux_diagonalShear]
    congr 1
    push_cast
    ring_nf
  have hchange : (∫ q : RealPlane, G (aux_diagonalShear q)) =
      ∫ v : RealPlane, G v :=
    aux_measurePreserving_diagonalShear.integral_comp
      aux_diagonalShear.toHomeomorph.measurableEmbedding G
  unfold aux_fourierReal
  calc
    (∫ z : ℝ, (∫ p : ℝ, f (z + p, p)) *
        Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * z * ξ))) =
        ∫ z : ℝ, (∫ p : ℝ, (f (z + p, p) : ℂ)) *
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * z * ξ)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          apply congrArg (fun c : ℂ => c *
            Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * z * ξ)))
          exact (integral_ofReal (f := fun p : ℝ => f (z + p, p))).symm
    _ = ∫ z : ℝ, ∫ p : ℝ, (f (z + p, p) : ℂ) *
          Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * z * ξ)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [← integral_mul_const]
    _ = ∫ q : RealPlane, F q := by
          have hprod : (∫ q : RealPlane, F q) =
              ∫ z : ℝ, ∫ p : ℝ, F (z, p) := by
            simpa only [Measure.volume_eq_prod] using integral_prod F hF
          calc
            (∫ z : ℝ, ∫ p : ℝ, (f (z + p, p) : ℂ) *
                Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * z * ξ))) =
                ∫ z : ℝ, ∫ p : ℝ, F (z, p) := by
                  apply integral_congr_ae
                  filter_upwards [] with z
                  apply integral_congr_ae
                  filter_upwards [] with p
                  dsimp [F, S, phase, aux_diagonalShear]
            _ = ∫ q : RealPlane, F q := hprod.symm
    _ = ∫ q : RealPlane, G (aux_diagonalShear q) := by
          apply integral_congr_ae
          filter_upwards [] with q
          exact hFG q
    _ = ∫ v : RealPlane, G v := hchange
    _ = aux_fourierPlane f (ξ, -ξ) := by
          unfold aux_fourierPlane
          apply integral_congr_ae
          filter_upwards [] with v
          dsimp [G]
          congr 1
          push_cast
          ring_nf
end Auto
