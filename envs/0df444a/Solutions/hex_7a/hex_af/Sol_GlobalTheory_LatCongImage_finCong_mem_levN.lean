-- Prove2me | solution 1 for GlobalTheory.LatCongImage.finCong_mem_levN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:20:56.59348+00:00
-- url     : https://prove2.me/submissions/086f9098-2772-4d22-89f2-4ce9159930a0

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_6a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatSmulMemLattice
import Definitions.hex_50.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContained
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_LatCongImage_exists_nat_mul_mem_family
import Theorems.hex_4c.hex_03.Thm_GlobalTheory_LatCongImage_exists_nat_mul_mem_of_latHat
import Theorems.hex_a6.hex_58.Thm_GlobalTheory_LatCongImage_exists_single_mem_latHat
import Theorems.hex_91.hex_7c.Thm_GlobalTheory_LatCongImage_mul_apply_mem
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_LatCongImage_natCast_isUnit
import Theorems.hex_d5.hex_bb.Thm_GlobalTheory_LatCongImage_swap_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory.LatCongImage
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
theorem solution : ∀ (D : D7) (V : HSp D) (n : ℕ) (P : principalLevelFrame.RowPsi V n) (hF : D.host.F = maximalRealSubfield D.host.E), StdFrame hF P → ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧ ∀ k ∈ GfC V, GlobalTheory.Member.FinCong V N' k → k ∈ principalLevelFrame.levN P N := by
  intro D V n P hF hstd N hN
  obtain ⟨⟨β, β', hββ', hβ'β, hmat⟩, -⟩ := hstd
  obtain ⟨d₁, hd₁, h₁⟩ := exists_single_mem_latHat V
  obtain ⟨d₂, hd₂, h₂⟩ := exists_nat_mul_mem_of_latHat V
  obtain ⟨d, hd, hβd⟩ := exists_nat_mul_mem_family D.host.F
    (fun p : (Fin V.rank × Fin n) ⊕ (Fin n × Fin V.rank) => Sum.elim (fun q => β q.1 q.2) (fun q => β' q.1 q.2) p)
  refine ⟨N * d ^ 2 * d₁ * d₂, by positivity, ?_⟩
  intro k hk hc
  obtain ⟨κ, rfl⟩ := P.onto k hk
  refine ⟨κ, ?_, rfl⟩
  set M := finMat D.sp.cm.sig V.gram (P.ψ κ) with hM

  have hent : ∀ a b, ∃ y ∈ intT D.host.F,
      (M - 1) a b = ((N * d ^ 2 : ℕ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) * y := by
    intro a b
    obtain ⟨y, hy, e⟩ := hc _ (h₁ b)
    refine ⟨(d₂ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) * y a, h₂ y hy a, ?_⟩
    have e1 := congrFun e a
    have e2 : (finHom V (P.ψ κ)).1.mulVec (Pi.single b (d₁ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)) a -
        (Pi.single b (d₁ : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) : Fin V.rank → _) a = (M - 1) a b * d₁ := by
      have hfm : (finHom V (P.ψ κ)).1 = M := rfl
      rw [hfm, Matrix.mulVec_single, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply, sub_mul]
      split_ifs <;> simp
    rw [Pi.sub_apply, e2, Pi.smul_apply, nsmul_eq_mul] at e1
    have hu := natCast_isUnit (E := D.host.E) D.host.F hd₁
    apply hu.mul_left_injective
    simp only
    rw [e1]
    push_cast
    ring
  choose Y hY hYe using hent
  have hmk := hmat κ
  rw [← hM] at hmk
  have hK : κ.1.1.map (swapCast hF).symm - 1 = β' * (M - 1) * β := by
    rw [hmk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hβ'β]
    congr 1
    rw [show β' * (β * (κ.1.1.map (swapCast hF).symm) * β') * β =
      (β' * β) * (κ.1.1.map (swapCast hF).symm) * (β' * β) by simp only [Matrix.mul_assoc], hβ'β, Matrix.one_mul,
      Matrix.mul_one]
  have hMY : M - 1 = ((N * d ^ 2 : ℕ) : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) • Matrix.of Y := by
    ext a b
    rw [hYe a b, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hK2 : ∀ i j, ∃ w ∈ intT D.host.F, (κ.1.1.map (swapCast hF).symm - 1) i j =
      (N : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) * w := by
    intro i j
    refine ⟨(((d : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) • β') * Matrix.of Y *
      ((d : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) • β)) i j, ?_, ?_⟩
    · refine mul_apply_mem _ _ _ (fun a b => mul_apply_mem _ _ _ ?_ ?_ a b) ?_ i j
      · intro a b; simpa using hβd (Sum.inr (a, b))
      · intro a b; exact hY a b
      · intro a b; simpa using hβd (Sum.inl (a, b))
    · rw [hK, hMY]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      generalize (β' * Matrix.of Y * β) i j = x
      push_cast
      ring
  have hC : ∀ i j, ∃ y ∈ ReciprocityTheory.Aut.ALint D.host.E,
      (κ.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) i j -
        (1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) i j = (N : ReciprocityTheory.Aut.AL D.host.E) * y := by
    intro i j
    obtain ⟨w, hw, e⟩ := hK2 i j
    refine ⟨swapCast hF w, swap_mem D.host.F hF hw, ?_⟩
    have e' := congrArg (swapCast hF) e
    rw [Matrix.sub_apply, map_sub, Matrix.map_apply, RingEquiv.apply_symm_apply, map_mul, map_natCast] at e'
    rw [← e']
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨?_, hC⟩
  show ∀ i j, (κ.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) i j ∈ ReciprocityTheory.Aut.ALint D.host.E
  intro i j
  obtain ⟨y, hy, e⟩ := hC i j
  rw [sub_eq_iff_eq_add] at e
  rw [e]
  refine add_mem (mul_mem (natCast_mem _ _) hy) ?_
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]
