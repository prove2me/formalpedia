-- Prove2me | solution 1 for GlobalTheory.SiegelPtAt.perLev_of_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:39.742762+00:00
-- url     : https://prove2.me/submissions/b61902cc-dbb9-4bf4-8c89-adf3a64d54c9

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ae.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSquareRootWeilPairingStandardStatement
import Definitions.hex_93.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUnimodularRiemannFormStatement
import Definitions.hex_5f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeLiftOfLevelSectionStatement
import Definitions.hex_45.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBasisCongrLevelModStatement
import Definitions.hex_a1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelPeriodOfSymplecticBasisStatement
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolUnifCompLinearEquivExistsStatement
import Definitions.hex_16.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodTorusComplexPointSiegelFamily
import Theorems.hex_ac.hex_cd.Thm_GlobalTheory_T_exists_appellHumbert_unimodular_riemannForm
import Theorems.hex_f5.hex_a6.Thm_GlobalTheory_T_exists_lattice_lift_of_level_section
import Theorems.hex_c5.hex_d0.Thm_GlobalTheory_T_exists_siegel_period_of_symplectic_basis
import Theorems.hex_2c.hex_c8.Thm_GlobalTheory_T_exists_symplectic_basis_congr_level_mod
import Theorems.hex_fd.hex_71.Thm_GlobalTheory_T_holUnif_comp_linearEquiv_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM GlobalTheory.KeyFam
open GlobalTheory GlobalTheory.SiegelPtAt
theorem solution (h k : ℕ) (P : Out.PolAV (Sp ℂ)) (lev : (Fin h ⊕ Fin h → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ P.A))
    (hg : P.g = h) (hk : 0 < k) (add : ∀ a b, lev (a + b) = lev a * lev b) (tors : ∀ a, lev a ^ k = 1)
    (weil : ∀ (a b : Fin h ⊕ Fin h → ℤ) (e : ℂˣ), (e : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (omegaStd a b : ℂ) / k) →
      Out.WeilIs P.A P.L k (lev a) (lev b) (unitOn e)) :
    ∃ τ : Matrix (Fin h) (Fin h) ℂ, PerLev P τ k lev := by
  obtain ⟨u, Hm, χ, Ef, hAH, hEf, hbij, halt, hfree, hfin, hrank, hW⟩ := GlobalTheory.T.exists_appellHumbert_unimodular_riemannForm h P hg
  obtain ⟨l, hl, hdvd⟩ := GlobalTheory.T.exists_lattice_lift_of_level_section h k P lev u Ef hk add tors weil (fun x y e he => hW k x y e hk he)
  obtain ⟨B, hB, hBl⟩ := GlobalTheory.T.exists_symplectic_basis_congr_level_mod h k u.Λ Ef l hk hrank halt hbij hdvd
  let v : Fin h ⊕ Fin h → (Fin h → ℂ) := fun i => (B (Pi.single i 1) : Fin h → ℂ)
  have hv : ∀ i j, (hermForm Hm (v i) (v j)).im =
      (omegaStd (Pi.single i 1 : Fin h ⊕ Fin h → ℤ) (Pi.single j 1) : ℝ) := fun i j => by
    rw [← hEf, hB]
  obtain ⟨τ, T, hs, hp, hT⟩ := GlobalTheory.T.exists_siegel_period_of_symplectic_basis h Hm v hAH.1 hAH.2.1 hv
  obtain ⟨u', hex, hΛ⟩ := GlobalTheory.T.holUnif_comp_linearEquiv_exists h P.A P.L u T
  have hBa : ∀ a, (B a : Fin h → ℂ) = ∑ i, a i • v i := fun a => by
    conv_lhs => rw [show a = ∑ i, a i • (Pi.single i 1 : Fin h ⊕ Fin h → ℤ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [v, map_sum, map_zsmul, Submodule.coe_sum, Submodule.coe_smul]
  refine ⟨τ, hg, hs, hp, u', fun z => ?_, fun n a b e hn he => ?_, fun a => ?_⟩
  · rw [hΛ]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := B.surjective ⟨T z, hz⟩
      refine ⟨a, T.injective ?_⟩
      rw [hT, ← hBa, ha]
    · rintro ⟨a, rfl⟩
      rw [hT, ← hBa]
      exact (B a).2
  · have := hW n (B a) (B b) e hn (by rw [hB]; exact he)
    rwa [hex, hex, map_smul, map_smul, hT, hT, ← hBa, ← hBa]
  · rw [hl, hex, map_smul, hT, ← hBa]
    obtain ⟨m, hm⟩ := hBl a
    have e : ((l a : u.Λ) : Fin h → ℂ) = (B a : Fin h → ℂ) + (k : ℂ) • (m : Fin h → ℂ) := by
      rw [← sub_eq_iff_eq_add', ← Submodule.coe_sub, hm, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℂ]
      norm_cast
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    rw [e, smul_add, smul_smul, inv_mul_cancel₀ hk', one_smul, u.ex_add, (u.ker _).2 m.2, _root_.mul_one]
