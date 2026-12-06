-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.exists_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:10.034931+00:00
-- url     : https://prove2.me/submissions/3457d871-4b14-48e8-a4b9-8aaaf51aee00

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_8b.hex_c3.Thm_GlobalTheory_LvT_Pts_exists_lattice
import Theorems.hex_52.hex_9d.Thm_GlobalTheory_LvT_Pts_toO_smul
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_LvT_Pts_mem_of_f_ne
import Theorems.hex_ca.hex_22.Thm_GlobalTheory_LvT_Pts_pp_ext
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_LvT_Pts_TAt_ne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ae.hex_4f.Thm_GlobalTheory_GO_SplitGlue_exists_selfDual_prescribed
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (h : TAt T ST) {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (hu : IsUnimodular (hStd E n) N) (p : ∀ P : ST, LocF.PP (locF (h.unif P)) n) :
    ∃ (e : Deco E n ST ∅) (he : e.Ok), AgreeOff ST N e.N ∧ ∀ P, pair (h.unif P) e he = p P := by
  classical
  have key : ∀ s : Finset ST, ∃ N' : Submodule (𝓞 E) (Sp E n), Submodule.IsLattice E N' ∧ IsUnimodular (hStd E n) N' ∧
      AgreeOff ST N N' ∧ ∀ P ∈ s, ∀ x, x ∈ localization₂ P.1.asIdeal N' ↔ x ∈ (p P).1.L := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨N, hN, hu, fun _ _ => rfl, fun P hP => absurd hP (Finset.notMem_empty _)⟩
    | insert P s _ ih =>
      obtain ⟨N₁, a1, a2, a3, a4⟩ := ih
      obtain ⟨M, hM, hMp⟩ := exists_lattice (h.unif P) (p P)
      obtain ⟨N₂, b1, b2, b3, b4⟩ := GlobalTheory.GO.SplitGlue.exists_selfDual_prescribed E n N₁ M P.1 (h.ne P) a1 a2 hM
      refine ⟨N₂, b1, b2, fun w hw => (a3 w hw).trans (b4 w (hw P).1 (hw P).2).symm, fun Q hQ x => ?_⟩
      by_cases e : Q = P
      · subst e; rw [b3]; exact hMp x
      · rw [b4 Q.1 (fun e' => e (Subtype.ext e')) (h.st P Q)]
        exact a4 Q ((Finset.mem_insert.1 hQ).resolve_left e) x
  obtain ⟨N', a1, a2, a3, a4⟩ := key Finset.univ
  replace a4 := fun P => a4 P (Finset.mem_univ P)
  have hs : ∀ (P : ST) (a : 𝓞 E), ∀ x ∈ localization₂ P.1.asIdeal N',
      (p P).1.f (a • x) = Ideal.Quotient.mk P.1.asIdeal a * (p P).1.f x := fun P a x hx => by
    rw [← toO_smul P.1, ← resP_toO]
    exact (p P).2.smul _ _ ((a4 P x).1 hx)
  have he : (⟨N', fun P => (p P).1.f, fun w => absurd w.2 (Finset.notMem_empty _)⟩ : Deco E n ST ∅).Ok := by
    refine ⟨a1, a2, fun P x hx y hy => (p P).2.add x ((a4 P x).1 hx) y ((a4 P y).1 hy), hs,
      fun P x hx => (p P).2.off x fun h' => hx ((a4 P x).2 h'), fun P => ?_,
      fun w => absurd w.2 (Finset.notMem_empty _), fun w => absurd w.2 (Finset.notMem_empty _),
      fun w => absurd w.2 (Finset.notMem_empty _), fun w => absurd w.2 (Finset.notMem_empty _),
      fun w => absurd w.2 (Finset.notMem_empty _)⟩
    obtain ⟨x, hx⟩ := (p P).2.ne
    have hx' := (a4 P x).2 (mem_of_f_ne _ hx)
    obtain ⟨s, hs', hx''⟩ := (memLoc _ _ _).1 hx'
    exact ⟨_, hx'', by
      show (p P).1.f (s • x) ≠ 0
      rw [hs P s x hx']; exact mul_ne_zero (mk_ne_zero hs') hx⟩
  exact ⟨_, he, a3, fun P => pp_ext (a4 P) fun _ _ => rfl⟩
end GlobalTheory.LvT.Pts
