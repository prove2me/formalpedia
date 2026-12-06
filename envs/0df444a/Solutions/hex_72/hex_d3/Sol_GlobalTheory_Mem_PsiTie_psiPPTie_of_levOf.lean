-- Prove2me | solution 1 for GlobalTheory.Mem.PsiTie.psiPPTie_of_levOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:21.836063+00:00
-- url     : https://prove2.me/submissions/7e77b71c-1d27-43c3-b9d3-ee49f20af4ae

import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_08.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevels
import Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res
import Theorems.hex_d2.hex_2d.Thm_GlobalTheory_Mem_PsiTie_baseLevel_character_preserved_placewiseIdentity
import Theorems.hex_7c.hex_dd.Thm_GlobalTheory_Mem_PsiTie_sym_tie
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_Mem_R3_psiC_of_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiTie
theorem solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r) (cG : G0 L.Pg X.toD7.R.r ≃* G0g X.toD7.nd) (plg : (Σ k : Fin 2, X.toD7.nd.PlG k) ≃ L.Pg) (iso : ∀ kv : (Σ k : Fin 2, X.toD7.nd.PlG k), ZMod (X.toD7.host.g kv.1) ≃+* kP (plg kv).1), I.Ok → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → (∀ kv, ((plg kv : L.Pg) : Pl X.toD7.host.E) = X.toD7.naut.plGw kv.1 kv.2) → (∀ g kv, eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (X.toD7.host.g kv.1) →+* kP (plg kv).1) ((eG.trans cG) g kv)) → PsiPPTie X.toD7 (lev0 I) (chr0 I) (lev1 I) (chr1 I) (eG.trans cG) := by
  intro X px I U L eG cG plg iso hOk hLev hId hpl hbc
  have hψ : ∀ P (h : P ∈ (X.B.primes px).vGs), psiC I P = I.Ch.psi0 ⟨P, h⟩ := fun P h => psiC_of_mem I h
  have hP0 := baseLevel_character_preserved_placewiseIdentity (S := (X.B.primes px).vGs) hLev.Pg eG (fun g P h h' => hId g P h h') (psiC I)
  have hS := sym_tie I.Ch hLev.Pg eG (fun g P h h' => hId g P h h') (psiC I) hψ
  refine ⟨L.Pg, plg, fun kv => (iso kv).symm, psiC I, eG, ?_, ?_⟩
  · refine ⟨hpl, ?_, ?_, hP0.1, hP0.2, hS.1, hS.2⟩
    · intro g kv
      rw [hbc g kv]
      apply Units.ext
      ext i j
      simp [Matrix.GeneralLinearGroup.map, Formalism.UG.bc]
    · intro PP hPP
      rw [hLev.Pg] at hPP
      rw [psiC_of_mem I hPP]
      exact hOk.ch_ok.psi_zero_nontrivial_character _
  · intro kv c b hb
    have hw : ((plg kv : L.Pg) : Pl X.toD7.host.E) ∈ (X.B.primes px).vGs := hLev.Pg ▸ (plg kv).2
    have h := hOk.weil ⟨_, hw⟩ c b hb
    rw [psiC_of_mem I hw]
    refine h.trans ?_
    have hq : Formalism.L2.Col.qOf ((⟨_, hw⟩ : {w // w ∈ (X.B.primes px).vGs}) : Pl X.B.fields.E) = X.toD7.host.g kv.1 :=
      absNorm_eq_of_res X.toD7 (iso kv).symm
    rw [hq]
