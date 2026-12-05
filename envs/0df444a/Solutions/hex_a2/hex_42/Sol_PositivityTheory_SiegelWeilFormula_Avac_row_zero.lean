-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.row_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:32.111317+00:00
-- url     : https://prove2.me/submissions/105f5d6c-7d50-4312-8fdb-d552c08f396a

import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Definitions.hex_b5.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_SubMulRight
import Theorems.hex_cd.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_Avac_form_apply
import Theorems.hex_e6.hex_ae.Thm_PositivityTheory_SiegelWeilFormula_Avac_unit_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {n : ℕ} {i₀ : Fin n} (c : AE F E →+* AE F E) (ε : ℤˣ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)} {lam : (AE F E)ˣ}
    (hM : Mᵀ * Jm n ((ε : ℤ) : AE F E) * M.map c = Jm n ((ε : ℤ) : AE F E))
    (hcol : ∀ a, M a (Sum.inl i₀) = if a = Sum.inl i₀ then (lam : AE F E) else 0) :
    ∀ b, b ≠ Sum.inr i₀ → M (Sum.inr i₀) b = 0 := by
  intro b hb
  have e := congrFun (congrFun hM b) (Sum.inl i₀)
  rw [form_apply, Finset.sum_eq_single i₀] at e
  · simp only [hcol, if_true, Sum.inr.injEq, reduceCtorEq, if_false, map_zero, mul_zero, add_zero] at e
    have hr : Jm n ((ε : ℤ) : AE F E) b (Sum.inl i₀) = 0 := by
      rcases b with b | b
      · simp
      · have : b ≠ i₀ := fun h => hb (h ▸ rfl)
        simp [Matrix.one_apply_ne this]
    rw [hr] at e
    have hu : IsUnit (((ε : ℤ) : AE F E) * c lam) := (unit_int ε).mul ((Units.map c.toMonoidHom lam).isUnit)
    have : ((ε : ℤ) : AE F E) * c lam * M (Sum.inr i₀) b = 0 := by rw [← e]; ring
    exact (hu.mul_right_eq_zero).1 this
  · intro k _ hk
    simp [hcol, hk]
  · simp
