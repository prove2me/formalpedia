-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.theta_mem
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T15:15:10.959899+00:00
-- url     : https://prove2.me/submissions/a7126cfa-7b98-4481-a520-b244008000f8

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

namespace CompanionTheoryMchLocal
open Formalism.UG Reformulated.TransposeInverseTheory
variable {A : Type} [CommRing A] {B : Type} [Field B] {n : Type} [Fintype n] [DecidableEq n]
theorem bc_transposeInv (φ : A →+* B) (g : GL n A) :
    Formalism.UG.bc φ (transposeInv g) = transposeInv (Formalism.UG.bc φ g) := by
  change (Units.map (RingHom.mapMatrix φ).toMonoidHom) (transposeInvFun g) =
    transposeInvFun ((Units.map (RingHom.mapMatrix φ).toMonoidHom) g)
  apply Units.ext
  ext i j
  simp [transposeInvFun, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.transpose_map]

theorem transposeInv_mem_GLint (O : Subring B) {g : GL n B}
    (hg : g ∈ Formalism.UG.GLint n O) : transposeInv g ∈ Formalism.UG.GLint n O := by
  change g ∈ (Formalism.UG.bc O.subtype).range at hg
  rcases hg with ⟨u, hu⟩
  change Formalism.UG.bc O.subtype u = g at hu
  rw [← hu, ← bc_transposeInv]
  exact ⟨transposeInv u, rfl⟩
end CompanionTheoryMchLocal

theorem solution {m : ℕ} (g : GL (Fin m) (Cv v)) :
    g ∈ KGL v m ↔ theta m g ∈ KGL v m := by
  change g ∈ Formalism.UG.GLint (Fin m) (Ov K v) ↔
    theta m g ∈ Formalism.UG.GLint (Fin m) (Ov K v)
  constructor
  · exact CompanionTheoryMchLocal.transposeInv_mem_GLint (Ov K v)
  · intro hg
    have h := CompanionTheoryMchLocal.transposeInv_mem_GLint (Ov K v) hg
    have ht : theta m (theta m g) = g := (theta m).left_inv g
    change theta m (theta m g) ∈ Formalism.UG.GLint (Fin m) (Ov K v) at h
    rw [ht] at h
    exact h

#print axioms solution
