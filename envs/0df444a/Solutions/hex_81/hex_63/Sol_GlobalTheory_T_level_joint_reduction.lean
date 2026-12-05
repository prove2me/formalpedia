-- Prove2me | solution 1 for GlobalTheory.T.level_joint_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:16:44.709828+00:00
-- url     : https://prove2.me/submissions/7634ea4a-4bd5-4c16-b1f7-f0e6270fbb9c

import Mathlib
import Definitions.hex_66.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReduction
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_16.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelJointReductionStatement
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_CompanionTheory_GunrJt_emb_injective
import Theorems.hex_2c.hex_84.Thm_GlobalTheory_CompanionTheory_GunrJt_integral_of_factor
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_CompanionTheory_GunrJt_measurable_image_ker
import Theorems.hex_e9.hex_d1.Thm_GlobalTheory_CompanionTheory_GunrJt_psi_gram
import Theorems.hex_b5.hex_0f.Thm_GlobalTheory_CompanionTheory_GunrJt_range_emb
import Theorems.hex_85.hex_86.Thm_GlobalTheory_CompanionTheory_GunrJt_redHom_surjective
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_CompanionTheory_GunrJt_trace_red
import Theorems.hex_84.hex_a4.Thm_GlobalTheory_CompanionTheory_GunrVol_volLat
import Theorems.hex_0f.hex_10.Thm_GlobalTheory_CompanionTheory_SiegLoc_gauss_full
import Theorems.hex_4b.hex_da.Thm_GlobalTheory_T_level_characters_unramified
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_T_unramified_quotient_card
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.lattice_volume_unramified : PositivityTheory.SiegelWeilFormula.Gunr.VolLat := by
  first | exact @GlobalTheory.CompanionTheory.GunrVol.volLat | exact GlobalTheory.CompanionTheory.GunrVol.volLat | (intros; apply GlobalTheory.CompanionTheory.GunrVol.volLat <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.GunrJt
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M n d : ℕ} {J : Matrix (Fin M) (Fin M) E} {T : Matrix (Fin n) (Fin n) E}
  {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)} {ψv : Fv F v → ℂ} {S : Subring (Fv F v ⊗[F] E)}
  {σS : S →+* S} {ϖ : Fv F v} {ε : ℤ}
theorem jtLev : JtLev := by
  intro F E _ _ _ _ _ σ M n d J T bs v ψv S σS ϖ ε hG μv hμ k X hX
  have hvol : μv (latV bs v) = 1 := GlobalTheory.T.lattice_volume_unramified F E σ M n d J T bs v ψv S σS ϖ ε hG μv hμ
  have hlev : IsLevelChars σS hG.pS (hG.psiLev (one_mem _)) :=
    GlobalTheory.T.level_characters_unramified F E σ M n d J T bs v ψv S σS ϖ ε hG 1 (one_mem _) norm_one
  have hR : IsUnrQuad S σS hG.pS (Ideal.absNorm v.asIdeal) ε := hG.quad
  have hfin : ∀ k, Finite (S ⧸ lev hG.pS k) := fun k => Nat.finite_of_card_ne_zero (by
    rw [GlobalTheory.T.unramified_quotient_card S σS hG.pS _ ε hR k]
    have := hR.one_lt
    exact pow_ne_zero _ (by omega))
  letI : ∀ k, Fintype (S ⧸ lev hG.pS k) := fun k => Fintype.ofFinite _
  have hε : (ε : ℂ) ^ 2 = 1 := by
    rcases hR.eps with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousAdd (Fv F v ⊗[F] E) := IsModuleTopology.toContinuousAdd (Fv F v) _
  haveI : μv.IsAddHaarMeasure := hμ.1
  have hB : red hG.pS k X ∈ hermMod σS hG.pS n k := ⟨X, hX, rfl⟩
  have hS : IsUnimod σS (matS S J hG.J_int) := hG.J_unimod
  have hgauss := GlobalTheory.CompanionTheory.SiegLoc.gauss_full hR hlev hε k (matS S J hG.J_int) hS (red hG.pS k X) hB
  have hint := integral_of_factor μv (emb S M n) (emb_injective S M n) (redHom hG.pS k M n)
    (redHom_surjective hG.pS k M n) (measurable_image_ker hG k) (by rw [range_emb hG]; exact hvol)
    (fun Y => (latV bs v).indicator 1 Y * ψv (trPair (Fv F v)
      (hG.hermLev k X hX : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (gramR (Fv F v) σ J Y)))
    (fun x => hG.psiLev (one_mem _) k (Matrix.trace (red hG.pS k X *
      (PositivityTheory.PfSWUS.Loc.cT (GlobalTheory.CompanionTheory.UnrDens.barσ σS hG.pS hR.fix_ϖ k) x * red hG.pS k (matS S J hG.J_int) * x))))
    (fun x => by
      have hm : emb S M n x ∈ (latV bs v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) := by
        rw [← range_emb hG]; exact ⟨x, rfl⟩
      rw [Set.indicator_of_mem hm, Pi.one_apply, one_mul, psi_gram hG k X hX x]
      congr 1
      exact (trace_red hG k X x).symm)
    (fun Y hY => by
      rw [range_emb hG] at hY
      rw [Set.indicator_of_notMem hY, zero_mul])
  have hc0 : (Fintype.card (Matrix (Fin M) (Fin n) (S ⧸ lev hG.pS k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Matrix (Fin M) (Fin n) (S ⧸ lev hG.pS k)))
  unfold jtR
  rw [hint, hgauss, Nat.card_eq_fintype_card, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
end GlobalTheory.CompanionTheory.GunrJt
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.SiegelWeilFormula.Gunr.JtLev := by
  first | exact @GlobalTheory.CompanionTheory.GunrJt.jtLev | exact GlobalTheory.CompanionTheory.GunrJt.jtLev | (intros; apply GlobalTheory.CompanionTheory.GunrJt.jtLev <;> assumption)
