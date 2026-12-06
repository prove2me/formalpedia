-- Prove2me | solution 1 for GlobalTheory.LevelIndex.relIndex_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:01:43.535747+00:00
-- url     : https://prove2.me/submissions/63a1eb16-a315-4a07-80c6-f9db7dc94b82

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_04.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingEquivAdicCompletionMemIntegersIff
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIntVIffOfSplitting
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitStabGLIffMemRange
import Definitions.hex_f3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexCongPre
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerIndex
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalLevelRelIndexAtLevelPrimeSelfDual
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_LatticeStabLocal_mem_levelAfL_iff
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_LevelIndex_exists_glue
import Theorems.hex_34.hex_34.Thm_GlobalTheory_LevelIndex_local_level_relIndex_at_level_prime_selfDual
import Theorems.hex_1f.hex_02.Thm_GlobalTheory_LevelIndex_not_mem_both
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_LevelIndex_prod_over
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_LevelIndex_relIndex_at_g
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_LevelIndex_relIndex_selfDual
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_relIndex_eq_prod_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.LevelIndex
section Places
variable {F : Type} [Field F] [NumberField F]
end Places
end GlobalTheory.LevelIndex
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
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelIndex
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
variable {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
theorem solution (hp : ∀ i, (gp i).Prime) (hne : gp 0 ≠ gp 1) {f : ℕ}
    (hg : ∀ i, Nat.card {v : HeightOneSpectrum (𝓞 F) // (gp i : 𝓞 F) ∈ v.asIdeal} = f ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (gp i : 𝓞 F) ∈ v.asIdeal → Nat.card (𝓞 F ⧸ v.asIdeal) = gp i)
    (hT : Nat.card {v : HeightOneSpectrum (𝓞 F) // (A.T : 𝓞 F) ∈ v.asIdeal} = f ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (A.T : 𝓞 F) ∈ v.asIdeal → Nat.card (𝓞 F ⧸ v.asIdeal) = A.T)
    (hfr : ∀ N, IsSelfDualLat (sp.cm.sig : E →+* E) sp.gram0 N → HasFrames sp N)
    (H : HasOverLattice L) {N : Submodule (𝓞 E) (Fin R.k → E)}
    (hN₁ : IsSelfDualLat (sp.cm.sig : E →+* E) sp.gram0 N) (hUK : L.U ≤ levelAfL sp.cm.sig sp.gram0 N) :
    ((L.U.relIndex (levelAfL sp.cm.sig sp.gram0 N) : ℕ) : ℝ) =
      idxColLoc (gp 0) R.k ^ f * idxColLoc (gp 1) R.k ^ f * ((A.T : ℝ) ^ R.k - 1) ^ f := by
  classical
  obtain ⟨hTg, N₀, hN₀, hloc, hle₀, -⟩ := H
  have hN := hfr N hN₁
  have hN₀' := hfr N₀ ⟨hN₀.1, hN₀.2.1, hN₀.2.2.1⟩
  have hK := GlobalTheory.LatticeStabLocal.mem_levelAfL_iff _ _ sp.cm.sig _ sp.gram0 N hN.1
  have hle : ∀ v, L.Uloc v ≤ levelVL sp.cm.sig sp.gram0 v N := fun v x hx => by
    obtain ⟨g, hg, e, h1⟩ := exists_glue v x (L.Uloc_le v hx)
    have hgU : g ∈ L.U := (L.U_eq g).2 ⟨hg, fun w => by
      by_cases hw : w = v
      · subst hw; rwa [e]
      · rw [h1 w hw]; exact one_mem _⟩
    exact e ▸ ((hK g).1 (hUK hgU)).2 v
  have hT' := A.T_prime
  have hidx := GlobalTheory.relIndex_eq_prod_local _ _ _ (fun v => bc (n := Fin R.k) (prV (E := E) v)) _
    (levelAfL sp.cm.sig sp.gram0 N) L.U (fun v => levelVL sp.cm.sig sp.gram0 v N) L.Uloc
    (((finite_over (hp 0)).toFinset ∪ (finite_over (hp 1)).toFinset) ∪ (finite_over hT').toFinset)
    (fun v x hx => exists_glue v x hx.1) hK L.U_eq (fun v hv => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or] at hv
      have e : L.Uloc v = levelVL sp.cm.sig sp.gram0 v N₀ := by
        rw [L.Uloc_hyp v hv.1.1 hv.1.2 hv.2]
        exact congrArg (level _ _) (hN₀.2.2.2.2.2 v hv.2).symm
      rw [← Subgroup.relIndex_eq_one, relIndex_selfDual hN hN₀' v (hle v) (hle₀ v), e,
        Subgroup.relIndex_self])
  rw [hidx, Nat.cast_prod, Finset.prod_union, Finset.prod_union,
    prod_over (hp 0) (hg 0).1 _ _ fun v hv => relIndex_at_g L hN 0 (hp 0) v ((hg 0).2 v hv) hv (hle v),
    prod_over (hp 1) (hg 1).1 _ _ fun v hv => relIndex_at_g L hN 1 (hp 1) v ((hg 1).2 v hv) hv (hle v),
    prod_over hT' hT.1 _ ((A.T : ℝ) ^ R.k - 1) fun v hv => by
      obtain ⟨φ, hφ⟩ := hloc v hv
      rw [relIndex_selfDual hN hN₀' v (hle v) (hle₀ v)]
      exact local_level_relIndex_at_level_prime_selfDual L v (hT.2 v hv) hv hφ]
  · rw [Finset.disjoint_left]
    intro v h0 h1
    exact not_mem_both (hp 0) (hp 1) hne v (by simpa using h0) (by simpa using h1)
  · rw [Finset.disjoint_left]
    intro v h0 h1
    rcases Finset.mem_union.1 h0 with h | h
    · exact not_mem_both hT' (hp 0) (hTg 0) v (by simpa using h1) (by simpa using h)
    · exact not_mem_both hT' (hp 1) (hTg 1) v (by simpa using h1) (by simpa using h)
