-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:01.89646+00:00
-- url     : https://prove2.me/submissions/b17b94b3-2dc7-4c39-b10d-8f2b705ae78d

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_12.hex_83.Thm_GlobalTheory_Mem_Col2_stepY_gam
import Theorems.hex_2e.hex_22.Thm_GlobalTheory_Mem_Col2_stepY_eq_one
import Theorems.hex_89.hex_18.Thm_GlobalTheory_Mem_Col2_stabAut_inj
import Theorems.hex_e9.hex_69.Thm_GlobalTheory_Mem_Col2_stepY_fin_orb
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ed.hex_33.Thm_Formalism_L2_Col_Deco_Lsh_act
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_Col_GSD_stab_inj
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok
import Theorems.hex_65.hex_c8.Thm_Formalism_L2_Col_toGLm_mem_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) (hI : ∀ b P, (Θ b P).H.FiniteIndex)
    (hr : ∀ b P g, ∃ m : ℕ, 0 < m ∧ (Θ b P).lam g ^ m = 1)
    (hy : ∀ N, Submodule.IsLattice X.E N → (y.ys N).Finite) : (stepY ST y β Λ Θ pref).Ok where
  fin_orb := stepY_fin_orb y β Λ Θ pref hX hI hy
  fin_stab b p :=
    haveI := autO_finite (posStar_of_ok hX) p.1.1.deco.2.lat
    Finite.of_injective _ (stabAut_inj y β Λ Θ pref b p)
  unit b g := by
    have h : Formalism.UG.cT (starRingEnd X.E) (toGLm X.E n g.1.1 : Matrix (Fin n) (Fin n) X.E) * (1 : Matrix (Fin n) (Fin n) X.E) *
      (toGLm X.E n g.1.1 : Matrix (Fin n) (Fin n) X.E) = 1 := toGLm_mem_UJ g.1
    rw [Matrix.mul_one] at h
    exact h
  root b g := by
    have h1 : IsOfFinOrder ((Λ b).chr g.2.1) := MonoidHom.isOfFinOrder _ (isOfFinOrder_of_finite _)
    have h2 : IsOfFinOrder ((Θ b).chr g.2.2) := by
      rw [show (Θ b).chr g.2.2 = ∏ P, (Θ b P).lam (piProj (fun P => (Θ b P).H) P g.2.2) from
        piChar_apply (fun P => (Θ b P).H) (fun P => (Θ b P).lam) g.2.2]
      exact Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one
        fun P _ => isOfFinOrder_iff_pow_eq_one.2 (hr b P _)
    exact isOfFinOrder_iff_pow_eq_one.1 (h1.mul h2)
  lsh_smul b g p x := by
    rw [stepY_gam]
    show _ ∈ (p.1.1.deco.1.act g.1.1 g.2.1.1).Lsh ↔ _
    rw [Deco.Lsh_act _ g.1.2, mem_gmap, LinearEquiv.symm_apply_apply]
  lsh_lat b p := p.1.1.deco.2.Lsh_lattice
  stab_inj b g p h h1 := stepY_eq_one y β Λ Θ pref b g p h
    (Subtype.ext ((toGLm X.E n).injective (h1.trans (map_one _).symm)))
end GlobalTheory.Mem.Col2
