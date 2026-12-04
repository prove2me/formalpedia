-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.line_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:27:15.826753+00:00
-- url     : https://prove2.me/submissions/9ae6043f-95d8-481d-aa58-931aeb475b2a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_66.hex_d3.Thm_GlobalTheory_Mem_Col2_TilX_hform_one_single
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1) (σ : E →+* E) {w : Fin N → E} (hw : w ≠ 0)
    (f : (Fin n → E) → (Fin N → E)) (hf : ∀ x j, f x j = if h : j.1 < n then x ⟨j.1, h⟩ else 0)
    (h : ∀ x, hform σ (1 : Matrix (Fin N) (Fin N) E) (f x) w = 0) (a : E) :
    ∃ b : E, Pi.single (Br.iL hN) a = b • w := by
  have h0 : ∀ j : Fin n, w (Br.iC hN j) = 0 := fun j => by
    have e : f (Pi.single j 1) = Pi.single (Br.iC hN j) 1 := by
      funext i
      rw [hf]
      split_ifs with hi
      · by_cases e : i = Br.iC hN j
        · subst e
          rw [Pi.single_eq_same]
          have : (⟨(Br.iC hN j).1, hi⟩ : Fin n) = j := Fin.ext rfl
          rw [this, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne]
          intro e2
          have e3 : i.1 = j.1 := congrArg Fin.val e2
          exact e (Fin.ext e3)
      · rw [Pi.single_eq_of_ne]
        intro e
        exact hi (by rw [e]; exact j.2)
    have h1 := h (Pi.single j 1)
    rw [e, hform_one_single, map_one, one_mul] at h1
    exact h1
  have hl : w (Br.iL hN) ≠ 0 := fun hl => hw (by
    funext i
    by_cases hi : i.1 < n
    · exact h0 ⟨i.1, hi⟩
    · have e : i = Br.iL hN := Fin.ext (by show i.1 = n; have := i.2; omega)
      rw [e]; exact hl)
  refine ⟨a / w (Br.iL hN), ?_⟩
  funext i
  by_cases e : i = Br.iL hN
  · subst e
    rw [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hl]
  · rw [Pi.single_eq_of_ne e, Pi.smul_apply, smul_eq_mul]
    have hi : i.1 < n := by
      have := i.2
      have h2 : i.1 ≠ n := fun h3 => e (Fin.ext h3)
      omega
    have := h0 ⟨i.1, hi⟩
    rw [show Br.iC hN ⟨i.1, hi⟩ = i from Fin.ext rfl] at this
    rw [this, mul_zero]
end GlobalTheory.Mem.Col2.TilX
