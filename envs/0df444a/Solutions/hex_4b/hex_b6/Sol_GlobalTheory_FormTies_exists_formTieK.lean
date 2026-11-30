-- Prove2me | solution 1 for GlobalTheory.FormTies.exists_formTieK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:04:20.236168+00:00
-- url     : https://prove2.me/submissions/620e798a-7bfb-479e-8283-3f8501b13b51

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.FormTies
theorem _root_.solution {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra B.KO K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (jj : Bs.J → ℕ) (X : HeightOneSpectrum (𝓞 K) → ∀ i, WeightAlgebra.PJ D B P6 (jj i))
    (p : HeightOneSpectrum (𝓞 K) → ℕ) (ka wL wF : ∀ i, WeightFamilies.Wt D (jj i)) (T : ℕ)
    (ρ : ∀ i, Representation B.KO P (B.Cusp (jj i) (ka i))) :
    ∃ (O' : OnObj S P oc) (z : ∀ i, (Fin (O'.nZ i) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp (jj i) (ka i)),
      (∀ i, O'.nZ i = Module.finrank B.KO (B.Cusp (jj i) (ka i))) ∧ O'.pde = O.pde ∧ O'.U = O.U ∧
      ∀ v i, FormTieK (X v i) hinj EX (p v) (ka i) (wL i) (wF i) T O' v i (z i) (fun g F => ρ i g F) := by
  let z : ∀ i, (Fin (Module.finrank B.KO (B.Cusp (jj i) (ka i))) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp (jj i) (ka i) :=
    fun i => ((Module.finBasis B.KO (B.Cusp (jj i) (ka i))).baseChange K).equivFun.symm
  let O' : OnObj S P oc :=
    { O with
      nZ := fun i => Module.finrank B.KO (B.Cusp (jj i) (ka i))
      ρ := fun i => repCoord (z i) (ρ i)
      V₀ := fun _ => ⊥
      e := fun _ => 0
      Ms := fun i => spanK (z i) (B.Mlat (jj i) (ka i) : Set _)
      φ := fun _ => 0
      Th1 := fun _ _ => ⊥
      Th := fun v i => spanK (z i) {F | (X v i).inc (ka i) F ∈
        (X v i).Theta (scalOfP B hinj EX (p v) (ka i) (wL i) (wF i) T) (ka i) (wL i) (wF i) T}
      ThK := fun v i => spanK (z i) ((X v i).shortTh (ka i) : Set _)
      Th0 := fun _ _ => ⊥
      ThJ := fun _ _ => ⊥
      X₃ := fun _ _ => ⊥
      σ := fun _ i => algebraMap B.KO K (sigRec B hinj EX (ka i) (wL i) (wF i) T : 𝓞 B.KO)
      θ' := fun _ _ => 0 }
  refine ⟨O', z, fun _ => rfl, rfl, rfl, fun v i => ⟨rfl, fun g F => ?_, rfl, rfl, rfl⟩⟩
  change (z i).symm ((ρ i g).baseChange K (z i ((z i).symm _))) = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.baseChange_tmul]
end GlobalTheory.FormTies
