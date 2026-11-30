-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:07.601337+00:00
-- url     : https://prove2.me/submissions/16d781c8-34f0-4348-b6e5-ba9eef1d403e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_1c.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_block
import Theorems.hex_0a.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_elem_apply
import Theorems.hex_54.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_det_sel
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_det_line
import Theorems.hex_ef.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_det_plane
import Theorems.hex_64.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
theorem _root_.solution (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.PosDef) (C : Finset (Fin N)) (ca cb : Fin N)
    (hC : ∀ c ∈ C, c < ca) (hab : ca < cb) :
    (∀ r s : Fin 2, schurPlane H C ca cb r s = minorIJ H (insert (![ca, cb] r) C) (insert (![ca, cb] s) C) /
      minorIJ H C C) ∧
    ∀ t : ℂ,
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) C C = minorIJ H C C ∧
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) (insert ca C) (insert ca C) =
        minorIJ H C C * herm2 (schurPlane H C ca cb) ![1, t] ![1, t] ∧
      minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) (insert cb (insert ca C))
        (insert cb (insert ca C)) = minorIJ H C C * (schurPlane H C ca cb).det := by
  have hpos : 0 < (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det :=
    (hH.submatrix (C.orderEmbOfFin rfl).injective).det_pos
  have hA : IsUnit (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det := hpos.ne'.isUnit
  have hmin : minorIJ H C C = (H.submatrix (C.orderEmbOfFin rfl) (C.orderEmbOfFin rfl)).det :=
    MinorCalc.minorIJ_eq_det H C C _ rfl rfl
  have hcb : ∀ c ∈ C, c < cb := fun c hc => (hC c hc).trans hab
  have hcr : ∀ r : Fin 2, ∀ c ∈ C, c < ![ca, cb] r := fun r c hc => by
    fin_cases r
    · exact hC c hc
    · exact hcb c hc
  have hnot : ∀ r : Fin 2, ![ca, cb] r ∉ C := fun r h => lt_irrefl _ (hcr r _ h)
  have hcard : ∀ r : Fin 2, (insert (![ca, cb] r) C).card = C.card + 1 := fun r =>
    Finset.card_insert_of_notMem (hnot r)
  have hca : ca ∉ C := hnot 0
  have hcb' : cb ∉ insert ca C := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab.ne', hnot 1⟩
  constructor
  · intro r s
    have h := minor_block H 1 1 C ca cb hA (fun _ : Fin 1 => ![ca, cb] r) (fun _ => ![ca, cb] s)
      (insert (![ca, cb] r) C) (insert (![ca, cb] s) C) (hcard r) (hcard s)
      (fun x hx => Finset.mem_insert_of_mem hx) (fun x hx => Finset.mem_insert_of_mem hx)
      (fun _ => Finset.mem_insert_self _ _) (fun _ => Finset.mem_insert_self _ _)
      (Subsingleton.strictMono _) (Subsingleton.strictMono _) (fun x hx _ => hcr r x hx)
      (fun x hx _ => hcr s x hx) (selCol r) (selCol s)
      (fun x _ l => Matrix.one_apply) (fun x _ l => Matrix.one_apply)
      (fun _ l => by fin_cases r <;> (simp [selCol, Matrix.one_apply] <;> congr))
      (fun _ l => by fin_cases s <;> (simp [selCol, Matrix.one_apply] <;> congr))
    rw [det_sel] at h
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [h, hmin, mul_div_cancel_left₀ _ hpos.ne']
  · intro t
    have hE : ∀ x ∈ C, ∀ l, (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) l x = if l = x then 1 else 0 :=
      fun x hx l => by
        have : ca ≠ x := fun e => hca (e ▸ hx)
        rw [elem_apply]
        simp [this]
    have hc0 : ∀ l, (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) l ca =
        (if l = ca then 1 else 0) + if l = cb then t else 0 := fun l => by
      rw [elem_apply]
      simp [eq_comm]
    have hc1 : ∀ l, (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) l cb = if l = cb then 1 else 0 := fun l => by
      rw [elem_apply]
      simp [hab.ne]
    refine ⟨?_, ?_, ?_⟩
    · have h := minor_block H _ _ C ca cb hA (m := 0) Fin.elim0 Fin.elim0 C C rfl rfl (fun _ h => h) (fun _ h => h)
        (fun y => y.elim0) (fun y => y.elim0) (fun y => y.elim0) (fun y => y.elim0)
        (fun _ _ y => y.elim0) (fun _ _ y => y.elim0) 0 0 hE hE (fun y => y.elim0) (fun y => y.elim0)
      rw [h, hmin, Matrix.det_isEmpty (n := Fin 0), mul_one]
    · have h := minor_block H _ _ C ca cb hA (fun _ : Fin 1 => ca) (fun _ => ca) (insert ca C) (insert ca C)
        (hcard 0) (hcard 0) (fun x hx => Finset.mem_insert_of_mem hx) (fun x hx => Finset.mem_insert_of_mem hx)
        (fun _ => Finset.mem_insert_self _ _) (fun _ => Finset.mem_insert_self _ _)
        (Subsingleton.strictMono _) (Subsingleton.strictMono _) (fun x hx _ => hC x hx) (fun x hx _ => hC x hx)
        (lineCol t) (lineCol t) hE hE (fun _ l => by rw [hc0]; simp [lineCol])
        (fun _ l => by rw [hc0]; simp [lineCol])
      rw [h, hmin, det_line]
    · have hcard2 : (insert cb (insert ca C)).card = C.card + 2 := by
        rw [Finset.card_insert_of_notMem hcb', Finset.card_insert_of_notMem hca]
      have hm : StrictMono ![ca, cb] := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · exact absurd hxy (lt_irrefl _)
        · exact hab
        · exact absurd hxy (by decide)
        · exact absurd hxy (lt_irrefl _)
      have hin : ∀ y, ![ca, cb] y ∈ insert cb (insert ca C) := fun y => by
        fin_cases y <;> simp
      have hu : ∀ y l, (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) l (![ca, cb] y) =
          (if l = ca then (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 y else 0) +
            if l = cb then (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℂ) 1 y else 0 := fun y l => by
        fin_cases y
        · simpa using hc0 l
        · simpa using hc1 l
      have h := minor_block H _ _ C ca cb hA ![ca, cb] ![ca, cb] (insert cb (insert ca C)) (insert cb (insert ca C))
        hcard2 hcard2 (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
        (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hin hin hm hm
        (fun x hx y => hcr y x hx) (fun x hx y => hcr y x hx) !![1, 0; t, 1] !![1, 0; t, 1] hE hE hu hu
      rw [h, hmin, det_plane]
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
