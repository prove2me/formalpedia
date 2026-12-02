-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.branching_proof
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:14:25.753749+00:00
-- url     : https://prove2.me/submissions/9665154f-28bd-4e29-a1bb-fabc0f2f4328

import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_ea.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameExtension
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_4c.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialDecompositionSpectralOfBranching
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Theorems.hex_c7.hex_66.Thm_Formalism_FourierDecayAlt_P_branching_compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q

theorem solution : Branching := by
--EXTRA--
  intro Wp _ _ _ P hOK huu z e π hz hT hty he hez hee
  obtain ⟨k, r, T, T', u, u'⟩ := P
  dsimp only at huu; subst u'
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := hOK.k_pos; dsimp only at this; omega⟩
  have hint : ∀ j : Fin (n + 1), ∃ m : ℤ, u ((j : ℕ) + 1) - u 1 = m := fun j =>
    hOK.int_u ((j : ℕ) + 1) (by simp only [Finset.mem_Icc]; omega)
  choose L hL using hint
  have hdec : ∀ i : ℕ, 1 ≤ i → i ≤ n → u (i + 1) + 1 ≤ u i := by
    intro i h1 h2
    have := hOK.gap i (by simp only [Finset.mem_Icc]; omega)
    simp only [Formalism.FourierDecayAlt.M.Par.lo, Formalism.FourierDecayAlt.M.Par.hi, max_self, min_self] at this
    linarith
  have hLanti : StrictAnti L := Fin.strictAnti_iff_succ_lt.mpr fun i => by
    have h1 := hL i.succ
    have h2 := hL i.castSucc
    have := hdec ((i : ℕ) + 1) (by omega) (by omega)
    simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2
    have : ((L i.succ : ℤ) : ℝ) < L i.castSucc := by linarith
    exact_mod_cast this
  set β : ℂ := (u 1 : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 with hβdef
  have hu : ∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) = u 1 + L j := by
    intro j; have := hL j
    have h : u ((j : ℕ) + 1) = u 1 + L j := by linarith
    exact_mod_cast h
  have hβ : ∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L j : ℂ) := by
    intro j; rw [hu j, hβdef]; ring
  obtain ⟨SK, hInt, hIrr, hCap⟩ :=
    Formalism.FourierDecayAlt.P.branching_compact Wp n r z e π u β L hz hT hty hLanti hβ he hez hee
  have hwid : ∀ i : Fin n, Formalism.FourierDecayAlt.M.Par.wid ⟨n + 1, r, T, T', u, u⟩ ((i : ℕ) + 1) =
      (L i.castSucc - L i.succ - 1).toNat := by
    intro i
    have h1 := hL i.succ
    have h2 := hL i.castSucc
    simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2
    simp only [Formalism.FourierDecayAlt.M.Par.wid, Formalism.FourierDecayAlt.M.Par.lo,
      Formalism.FourierDecayAlt.M.Par.hi, max_self, min_self]
    have : u ((i : ℕ) + 1) - 1 / 2 - (u ((i : ℕ) + 1 + 1) + 1 / 2) = ((L i.castSucc - L i.succ - 1 : ℤ) : ℝ) := by
      push_cast; linarith
    rw [this, ← Int.floor_toNat, Int.floor_intCast]
  let φ : Formalism.FourierDecayAlt.M.Ty ⟨n + 1, r, T, T', u, u⟩ → {M : Fin n → ℤ // Formalism.FourierDecayAlt.Qr.Box L M} :=
    fun ρ => ⟨fun j => L j.succ + 1 + ((ρ j : ℕ) : ℤ), fun j => by
      have hlt : (ρ j : ℕ) < Formalism.FourierDecayAlt.M.Par.wid ⟨n + 1, r, T, T', u, u⟩ ((j : ℕ) + 1) + 1 :=
        (ρ j).isLt
      have hw := hwid j
      have hs := hLanti (Fin.castSucc_lt_succ (i := j))
      beta_reduce
      constructor <;> omega⟩
  have hφinj : Function.Injective φ := by
    intro ρ ρ' h
    funext j
    have := congrFun (congrArg Subtype.val h) j
    simp only [φ] at this
    exact Fin.ext (by omega)
  have hφsurj : Function.Surjective φ := by
    rintro ⟨M, hM⟩
    refine ⟨fun j => ⟨(M j - L j.succ - 1).toNat, ?_⟩, ?_⟩
    · have hw := hwid j
      have := hM j; omega
    · apply Subtype.ext; funext j
      simp only [φ]; have := hM j; omega
  refine ⟨fun ρ => SK (φ ρ), ?_, fun ρ => hIrr (φ ρ), ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt ⊢
    exact ⟨hInt.1.comp hφinj, by rw [← hInt.2]; exact hφsurj.iSup_comp SK⟩
  · intro Bs hBs ρ w v hv
    rw [hCap Bs hBs (φ ρ) w v hv]
    congr 1
    simp only [Formalism.FourierDecayAlt.Qr.cpol, Formalism.FourierDecayAlt.Qr.shf, Formalism.FourierDecayAlt.M.xC,
      Formalism.FourierDecayAlt.M.rho, φ]
    refine Finset.prod_bij (fun j _ => (j : ℕ) + 1) (fun j _ => by simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ h => Fin.ext (by omega)) (fun b hb => ⟨⟨b - 1, by simp only [Finset.mem_Icc] at hb; omega⟩,
        Finset.mem_univ _, by simp only [Finset.mem_Icc] at hb; simp only; omega⟩) ?_
    intro j _
    rw [dif_pos ⟨by omega, by omega⟩]
    have key : ∀ (m : ℕ) (hm : m < n + 1 - 1), m = (j : ℕ) → ((ρ ⟨m, hm⟩ : ℕ) : ℝ) = ((ρ j : ℕ) : ℝ) := by
      rintro m hm rfl; rfl
    rw [key _ _ (by omega)]
    simp only [Formalism.FourierDecayAlt.M.Par.lo, max_self]
    have h1 := hu j.succ
    simp only [Fin.val_succ] at h1
    push_cast
    rw [h1, hβdef]
    push_cast
    ring

