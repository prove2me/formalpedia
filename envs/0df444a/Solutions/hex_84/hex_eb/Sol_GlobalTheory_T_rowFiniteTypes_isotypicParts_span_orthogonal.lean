-- Prove2me | solution 1 for GlobalTheory.T.rowFiniteTypes_isotypicParts_span_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:28.906019+00:00
-- url     : https://prove2.me/submissions/5985c81b-4fe7-43d2-a52e-441de4f2ad29

import Mathlib
import Definitions.hex_53.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypesIsotypicPartsSpanOrthogonal
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypesIsotypicPartsSpanOrthogonalStatement
import Theorems.hex_91.hex_72.Thm_Formalism_IndefR_Mult_mem_goodPart
import Theorems.hex_5c.hex_f9.Thm_Formalism_IndefR_Mult_postOn_apply
import Theorems.hex_df.hex_f9.Thm_GlobalTheory_DecompKer_isotIn_le_of_iso
import Theorems.hex_79.hex_ec.Thm_GlobalTheory_FinTypesRows_isMultMap_relevel
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_FinTypesRows_isotIn_le
import Theorems.hex_55.hex_37.Thm_GlobalTheory_FinTypesRows_isotIn_stable
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_FinTypesRows_mem_Minf_of
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FinTypesRows_minf_adm
import Theorems.hex_be.hex_6b.Thm_GlobalTheory_FinTypesRows_minf_sesq
import Theorems.hex_ed.hex_3f.Thm_GlobalTheory_FinTypesRows_minf_smooth
import Theorems.hex_5b.hex_a2.Thm_GlobalTheory_FinTypesRows_minf_stable
import Theorems.hex_7d.hex_67.Thm_GlobalTheory_FinTypesRows_mult_of_minf
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_HolDict_PrincLev_isOpen_congGroup
import Theorems.hex_78.hex_a3.Thm_GlobalTheory_IsotOrth_isotIn_orthogonal
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_IsotOrth_orbit_finite
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_LatCongImage_exists_nat_mul_mem_family
import Theorems.hex_4c.hex_03.Thm_GlobalTheory_LatCongImage_exists_nat_mul_mem_of_latHat
import Theorems.hex_91.hex_7c.Thm_GlobalTheory_LatCongImage_mul_apply_mem
import Theorems.hex_11.hex_70.Thm_GlobalTheory_LatCongImage_natCast_eq_tmul
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_LatCongImage_natCast_isUnit
import Theorems.hex_f5.hex_7b.Thm_GlobalTheory_LatCongImage_smul_eq
import Theorems.hex_d5.hex_bb.Thm_GlobalTheory_LatCongImage_swap_mem
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_a1.hex_c3.Thm_GlobalTheory_NatSmulMemLattice_exists_nat_smul_mem_lattice
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SpanIsot_mem_sSup_irr
import Theorems.hex_87.hex_d1.Thm_GlobalTheory_StdFrameCong_conj_mul
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_StdFrameCong_one_sub_signAt
import Theorems.hex_37.hex_a8.Thm_GlobalTheory_StdFrameCong_permMatrix_mem_Umax
import Theorems.hex_60.hex_23.Thm_GlobalTheory_StdFrameCong_pj_latHat_eq
import Theorems.hex_fe.hex_04.Thm_GlobalTheory_StdFrameCong_selfDual_lattice_coords_smul_ringOfIntegers_mem
import Theorems.hex_18.hex_0c.Thm_GlobalTheory_StdFrameCong_signAt_mem_Umax
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_StdFrameCong_swapCast_rfl_symm_tmul
import Theorems.hex_b4.hex_78.Thm_GlobalTheory_StdFrameCong_swap_mul_single
import Theorems.hex_ca.hex_65.Thm_GlobalTheory_T_exists_lattice_congruence_in_level_character_one
import Theorems.hex_af.hex_35.Thm_GlobalTheory_T_schur_pairing_invariant_under_standard_group
import Theorems.hex_47.hex_d6.Thm_GlobalTheory_T_unitary_congruence_conj_contains_congruence
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
namespace Formalism.IndefR.principalLevelFrame
section ConcProofs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] _root_.Formalism.IndefR.principalLevelFrame.instCMHost'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {M : Mult.DSModel V Sp} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)}
end ConcProofs
end Formalism.IndefR.principalLevelFrame
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.LatCongImage
variable {E : Type} [Field E] [NumberField E]
theorem exists_nat_smul_mem_L0 {D : D7} (V : HSp D) (v : V.V) : ∃ d : ℕ, 0 < d ∧ (d : 𝓞 D.host.E) • v ∈ V.L0 := by
  first
  | exact @_root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice
  | exact _root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice
  | (apply _root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice <;> assumption)
  | (intros; apply _root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NatSmulMemLattice.exists_nat_smul_mem_lattice ..)
end GlobalTheory.LatCongImage
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.LatCongImage
variable {E : Type} [Field E] [NumberField E]
theorem exists_nat_smul_frame {D : D7} (V : HSp D) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, (d : 𝓞 D.host.E) • V.frame j ∈ V.L0 := by
  classical
  choose d hd h using fun j => exists_nat_smul_mem_L0 V (V.frame j)
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Nat.cast_mul, mul_smul]
  exact V.L0.smul_mem _ (h j)
end GlobalTheory.LatCongImage
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.LatCongImage
variable {E : Type} [Field E] [NumberField E]
theorem exists_single_mem_latHat {D : D7} (V : HSp D) : ∃ d : ℕ, 0 < d ∧
    ∀ j, (Pi.single j (d : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) :
      Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) ∈ Formalism.L2.Pj.latHat V := by
  classical
  obtain ⟨d, hd, h⟩ := exists_nat_smul_frame V
  refine ⟨d, hd, fun j => ?_⟩
  apply AddSubgroup.subset_closure
  refine ⟨1, fun v => ?_, _, h j, ?_⟩
  · exact one_mem _
  · funext i
    rw [smul_eq V, map_smul, V.frame.repr_self, Finsupp.smul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, Finsupp.single_eq_same, smul_eq_mul, mul_one, natCast_eq_tmul]
      simp
    · rw [Pi.single_eq_of_ne hij]
      simp [Ne.symm hij]
end GlobalTheory.LatCongImage
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 400000
theorem GlobalTheory.LatCongImage.finCong_mem_levN : ∀ (D : D7) (V : HSp D) (n : ℕ) (P : principalLevelFrame.RowPsi V n) (hF : D.host.F = maximalRealSubfield D.host.E), StdFrame hF P → ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧ ∀ k ∈ GfC V, GlobalTheory.Member.FinCong V N' k → k ∈ principalLevelFrame.levN P N := by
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
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.principal_congruence_level_contained : ∀ (D : D7) (V : HSp D) (n : ℕ) (P : principalLevelFrame.RowPsi V n) (hF : D.host.F = maximalRealSubfield D.host.E), StdFrame hF P → ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧ ∀ k ∈ GfC V, GlobalTheory.Member.FinCong V N' k → k ∈ principalLevelFrame.levN P N := by
  first | exact @GlobalTheory.LatCongImage.finCong_mem_levN | exact GlobalTheory.LatCongImage.finCong_mem_levN | (intros; apply GlobalTheory.LatCongImage.finCong_mem_levN <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.FinTypesRows
theorem levN_open {D : D7} {V : HSp D} {n : ℕ} (P : principalLevelFrame.RowPsi V n) {hF : D.host.F = maximalRealSubfield D.host.E}
    (hP : StdFrame hF P) (N : ℕ) (hN : 0 < N) :
    ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ k ∈ U, k ∈ GfC V → k ∈ principalLevelFrame.levN P N := by
  obtain ⟨N', hN', h⟩ := GlobalTheory.T.principal_congruence_level_contained D V n P hF hP N hN
  exact ⟨GlobalTheory.HolDict.PrincLev.congGroup V N', GlobalTheory.HolDict.PrincLev.isOpen_congGroup V hN', fun k hk hkf => h k hkf hk⟩
end GlobalTheory.FinTypesRows
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
section Generic
variable {A R : Type} [CommRing A] [CommRing R] (e : A →+* R) {n r : ℕ}
  (β : Matrix (Fin r) (Fin n) R) (β' : Matrix (Fin n) (Fin r) R)
variable {e β β'}
theorem sub_one_mulVec_mem (hββ' : β * β' = 1) (hβ'β : β' * β = 1) (K : AddSubgroup (Fin r → R)) (T : Subring A)
    (hT : ∀ c ∈ T, ∀ w ∈ K, e c • w ∈ K) (hsign : ∀ j : Fin n, Keeps e β β' K (signAt j))
    (hperm : ∀ i j : Fin n, ∀ X, Keeps e β β' K X → Keeps e β β' K ((Equiv.swap i j).permMatrix A * X))
    (N : ℕ) (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ i j, ∃ y ∈ T, X i j - (1 : Matrix (Fin n) (Fin n) A) i j = ((2 * N : ℕ) : A) * y) :
    ∀ z ∈ K, ∃ w ∈ K, (β * X.map e * β') *ᵥ z - z = N • w := by
  have hf1 : β * (1 : Matrix (Fin n) (Fin n) A).map e * β' = 1 := by
    rw [Matrix.map_one _ (map_zero e) (map_one e), Matrix.mul_one, hββ']
  have hfsub : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X - Y).map e * β' = β * X.map e * β' - β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_sub _ (map_sub e), Matrix.mul_sub, Matrix.sub_mul]
  have hfadd : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X + Y).map e * β' = β * X.map e * β' + β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_add _ (map_add e), Matrix.mul_add, Matrix.add_mul]
  have hfsmul : ∀ (c : A) (X : Matrix (Fin n) (Fin n) A), β * (c • X).map e * β' = e c • (β * X.map e * β') :=
    fun c X => by
      have : (c • X).map e = e c • X.map e := by
        ext i j; simp
      rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have g1 : Keeps e β β' K 1 := fun y hy => by rw [hf1, Matrix.one_mulVec]; exact hy
  have gsub : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X - Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfsub, Matrix.sub_mulVec]; exact sub_mem (hX y hy) (hY y hy)
  have gadd : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X + Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfadd, Matrix.add_mulVec]; exact add_mem (hX y hy) (hY y hy)
  have g0 : Keeps e β β' K 0 := by
    have h := gsub 1 1 g1 g1
    rwa [sub_self] at h
  have gsmul : ∀ c ∈ T, ∀ X, Keeps e β β' K X → Keeps e β β' K (c • X) := fun c hc X hX y hy => by
    unfold Keeps at *; rw [hfsmul, Matrix.smul_mulVec]; exact hT c hc _ (hX y hy)
  have gsingle : ∀ i j : Fin n, Keeps e β β' K (single i j 2) := fun i j => by
    rw [← swap_mul_single, ← one_sub_signAt]
    exact hperm i j _ (gsub _ _ g1 (hsign j))
  choose y hyI hyE using hX
  let Z : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => 2 * y i j
  have gZ : Keeps e β β' K Z := by
    rw [Matrix.matrix_eq_sum_single Z]
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun i _ => ?_
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun j _ => ?_
    have e1 : single i j (Z i j) = y i j • single i j (2 : A) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_comm]
      rfl
    rw [e1]
    exact gsmul _ (hyI i j) _ (gsingle i j)
  have hZ : X - 1 = (N : A) • Z := by
    ext i j
    rw [Matrix.sub_apply, hyE i j]
    simp only [Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply]
    push_cast
    ring
  intro z hz
  refine ⟨(β * Z.map e * β') *ᵥ z, gZ z hz, ?_⟩
  have h1 : (β * X.map e * β') *ᵥ z - z = (β * (X - 1).map e * β') *ᵥ z := by
    rw [hfsub, hf1, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h1, hZ, hfsmul, Matrix.smul_mulVec, map_natCast, Nat.cast_smul_eq_nsmul]
end Generic
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem swapCast_symm_smul_mem {F1 : Subfield E} (h : F1 = maximalRealSubfield E) {n : ℕ}
    (L : Set (Fin n → E)) (hL : ∀ (y : 𝓞 E) (x : Fin n → E), x ∈ L → (fun i => (y : E) * x i) ∈ L)
    {c : AL E} (hc : c ∈ ALint E) {w : Fin n → GlobalTheoryTheory.GenusMassVolumes.Af F1 ⊗[F1] E} (hw : w ∈ latHat F1 E L) :
    (swapCast h).symm c • w ∈ latHat F1 E L := by
  subst h
  induction hc using Subring.closure_induction generalizing w with
  | mem x hx =>
    induction hw using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, hb, x', hx', rfl⟩ := hz
      rcases hx with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩
      · apply AddSubgroup.subset_closure
        refine ⟨b, hb, fun i => (y : E) * x' i, hL y x' hx', ?_⟩
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, swapCast_rfl_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      · apply AddSubgroup.subset_closure
        refine ⟨a * b, fun v => ?_, x', hx', ?_⟩
        · rw [map_mul]
          exact mul_mem (ha v) (hb v)
        · funext i
          simp only [Pi.smul_apply, smul_eq_mul, swapCast_rfl_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | zero => simpa using (latHat F1 E L).zero_mem
    | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
    | neg u _ hu => rw [smul_neg]; exact neg_mem hu
  | zero => simpa using (latHat F1 E L).zero_mem
  | one => simpa using hw
  | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem (ha hw) (hb hw)
  | neg a _ ha => rw [map_neg, neg_smul]; exact neg_mem (ha hw)
  | mul a b _ _ ha hb => rw [map_mul, mul_smul]; exact ha (hb hw)
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
theorem finCong_of_cong {D : D7} {V : HSp D} {n : ℕ} {P : principalLevelFrame.RowPsi V n}
    {hF : D.host.F = maximalRealSubfield D.host.E} (hS : StdFrame hF P) (N : ℕ) (κ : Formalism.AUTREP.GAf D.host.E n)
    (hκ : Formalism.L2.NG.Cong D.host.E n (2 * N) κ) : GlobalTheory.Member.FinCong V N (P.ψ κ) := by
  obtain ⟨⟨β, β', hββ', hβ'β, hmat⟩, hK⟩ := hS
  have hU : ∀ κ : Formalism.AUTREP.GAf D.host.E n, κ ∈ Umax D.host.E n →
      Keeps (swapCast hF).symm.toRingHom β β' (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V))
        (κ.1 : Matrix (Fin n) (Fin n) (AL D.host.E)) := fun κ h y hy => by
    have e1 := (((hK κ).1 h).2.1 y).1 hy
    rw [hmat κ] at e1
    exact e1
  intro z hz
  rw [pj_latHat_eq] at hz ⊢
  obtain ⟨w, hw, hw'⟩ := sub_one_mulVec_mem (e := (swapCast hF).symm.toRingHom) hββ' hβ'β
    (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (L0c D V)) (ALint D.host.E)
    (fun c hc w hw => swapCast_symm_smul_mem hF (L0c D V) (selfDual_lattice_coords_smul_ringOfIntegers_mem V) hc hw)
    (fun j => hU (ofUnitary _ (signAt_unitary j)) (signAt_mem_Umax j))
    (fun i j X hX y hy => by
      unfold Keeps at hX
      rw [conj_mul hβ'β, ← Matrix.mulVec_mulVec]
      exact hU (ofUnitary _ (permMatrix_unitary (Equiv.swap i j))) (permMatrix_mem_Umax (Equiv.swap i j)) _ (hX y hy))
    N _ hκ.2 z hz
  refine ⟨w, hw, ?_⟩
  show finMat D.sp.cm.sig V.gram (P.ψ κ) *ᵥ z - z = N • w
  rw [hmat κ]
  exact hw'
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
theorem exists_cong_finCong : ∀ (D : D7) (V : HSp D) (n : ℕ) (P : principalLevelFrame.RowPsi V n)
    (hF : D.host.F = maximalRealSubfield D.host.E), StdFrame hF P → ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧
      ∀ κ, Formalism.L2.NG.Cong D.host.E n N' κ → GlobalTheory.Member.FinCong V N (P.ψ κ) :=
  fun _ _ _ _ _ hS N hN => ⟨2 * N, by omega, fun κ hκ => finCong_of_cong hS N κ hκ⟩
end GlobalTheory.StdFrameCong
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_congruence_level_maps_into_lattice_congruence : ∀ (D : D7) (V : HSp D) (n : ℕ) (P : principalLevelFrame.RowPsi V n) (hF : D.host.F = maximalRealSubfield D.host.E), StdFrame hF P → ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N' κ → GlobalTheory.Member.FinCong V N (P.ψ κ) := by
  first | exact @GlobalTheory.StdFrameCong.exists_cong_finCong | exact GlobalTheory.StdFrameCong.exists_cong_finCong | (intros; apply GlobalTheory.StdFrameCong.exists_cong_finCong <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.FinTypesRows
theorem levOK_levS {D : D7} {V : HSp D} {n : ℕ} (P : principalLevelFrame.RowPsi V n) {hF : D.host.F = maximalRealSubfield D.host.E}
    (hP : StdFrame hF P) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) :
    principalLevelFrame.LevOK P (levS V β L) (levChi V β L) := by
  obtain ⟨N, hN, h⟩ := GlobalTheory.T.exists_lattice_congruence_in_level_character_one D V β L
  obtain ⟨N', hN', h'⟩ := GlobalTheory.T.exists_congruence_level_maps_into_lattice_congruence D V n P hF hP N hN
  exact ⟨N', hN', fun κ hκ => h _ (P.into κ) (h' κ hκ)⟩
end GlobalTheory.FinTypesRows
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory.DecompKer
theorem GlobalTheory.decomp_kernels_isotIn : ∀ (D : D7) (n : ℕ) (A : Type) [AddCommGroup A] [Module ℂ A] (ρ : Formalism.AUTREP.GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A) (B : A → A → ℂ), (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z) → (∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x)) → (∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) → (∀ π π' : Formalism.L2.NG.FinTyp D.host.E n, ¬ π.Iso π' → ∀ x ∈ principalLevelFrame.isotIn (D := D) ρ C π, ∀ y ∈ principalLevelFrame.isotIn (D := D) ρ C π', B x y = 0) → ∀ (ι : Type) (O : ι → A →ₗ[ℂ] A), (∀ i π, ∀ x ∈ principalLevelFrame.isotIn (D := D) ρ C π, O i x ∈ principalLevelFrame.isotIn (D := D) ρ C π) → ∀ x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, principalLevelFrame.isotIn (D := D) ρ C π, (∀ i, O i x = 0) → x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, (principalLevelFrame.isotIn (D := D) ρ C π ⊓ ⨅ i, LinearMap.ker (O i)) := by
  intro D n A _ _ ρ C B h1 h2 h3 h4 ι O hO x hx hOx
  classical
  let S := isoSetoid D.host.E n
  let q : Formalism.L2.NG.FinTyp D.host.E n → Quotient S := Quotient.mk S
  have hC : ∀ π, principalLevelFrame.isotIn (D := D) ρ C π ≤ C := fun π => iSup₂_le fun Φ h => h.2
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
  set t := f.support.image q with ht
  let y : Quotient S → A := fun c => ∑ π ∈ f.support with q π = c, f π
  have hxy : (f.sum fun _ xi => xi) = ∑ c ∈ t, y c := by
    rw [Finsupp.sum]
    exact (Finset.sum_fiberwise_of_maps_to (fun π hπ => Finset.mem_image_of_mem q hπ) _).symm
  have hrep : ∀ π c, q π = c → c.out.Iso π := fun π c hq =>
    Quotient.exact (s := S) (by rw [Quotient.out_eq]; exact hq.symm)
  have hyI : ∀ c, y c ∈ principalLevelFrame.isotIn (D := D) ρ C c.out := by
    intro c
    refine Submodule.sum_mem _ fun π hπ => ?_
    exact isotIn_le_of_iso ρ C (hrep π c (Finset.mem_filter.mp hπ).2) (hf π)
  have hni : ∀ c c' : Quotient S, c ≠ c' → ¬ c.out.Iso c'.out := by
    intro c c' hne hI
    apply hne
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound hI
  have hB0 : ∀ u ∈ C, B u 0 = 0 := by
    intro u hu
    have := h1 u hu 0 C.zero_mem 0 C.zero_mem 1
    simp only [smul_zero, add_zero, one_mul] at this
    simpa using this
  have hOy : ∀ i, ∀ c ∈ t, O i (y c) = 0 := by
    intro i c hc
    set u := O i (y c) with hu
    have huI : u ∈ principalLevelFrame.isotIn (D := D) ρ C c.out := hO i c.out (y c) (hyI c)
    have huC : u ∈ C := hC _ huI

    let Z : Submodule ℂ A :=
      { carrier := {v | v ∈ C ∧ B u v = 0}
        zero_mem' := ⟨C.zero_mem, hB0 u huC⟩
        add_mem' := fun {a b} ha hb => ⟨C.add_mem ha.1 hb.1, by
          have := h1 u huC a ha.1 b hb.1 1
          rw [one_smul] at this
          rw [this, ha.2, hb.2]; simp⟩
        smul_mem' := fun c' a ha => ⟨C.smul_mem c' ha.1, by
          have := h1 u huC 0 C.zero_mem a ha.1 c'
          rw [zero_add] at this
          rw [this, hB0 u huC, ha.2]; simp⟩ }
    have hsum : ∑ c' ∈ t, O i (y c') = 0 := by
      rw [← map_sum, ← hxy]; exact hOx i
    have hrest : ∑ c' ∈ t.erase c, O i (y c') ∈ Z := by
      refine Submodule.sum_mem _ fun c' hc' => ?_
      have hne : c' ≠ c := (Finset.mem_erase.mp hc').1
      have hv : O i (y c') ∈ principalLevelFrame.isotIn (D := D) ρ C c'.out := hO i c'.out (y c') (hyI c')
      exact ⟨hC _ hv, h4 c.out c'.out (hni c c' (Ne.symm hne)) u huI _ hv⟩
    have hueq : u = -∑ c' ∈ t.erase c, O i (y c') := by
      rw [eq_neg_iff_add_eq_zero, hu, Finset.add_sum_erase t (fun c' => O i (y c')) hc, hsum]
    have huZ : u ∈ Z := by rw [hueq]; exact Z.neg_mem hrest
    by_contra hne
    have := h3 u huC hne
    rw [huZ.2] at this
    simp at this
  rw [hxy]
  refine Submodule.sum_mem _ fun c hc => ?_
  refine Submodule.mem_iSup_of_mem c.out (Submodule.mem_inf.mpr ⟨hyI c, ?_⟩)
  exact Submodule.mem_iInf _ |>.mpr fun i => LinearMap.mem_ker.mpr (hOy i c hc)
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.kernel_vector_sum_of_isotypic_pieces : ∀ (D : D7) (n : ℕ) (A : Type) [AddCommGroup A] [Module ℂ A] (ρ : Formalism.AUTREP.GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A) (B : A → A → ℂ), (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z) → (∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x)) → (∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) → (∀ π π' : Formalism.L2.NG.FinTyp D.host.E n, ¬ π.Iso π' → ∀ x ∈ principalLevelFrame.isotIn (D := D) ρ C π, ∀ y ∈ principalLevelFrame.isotIn (D := D) ρ C π', B x y = 0) → ∀ (ι : Type) (O : ι → A →ₗ[ℂ] A), (∀ i π, ∀ x ∈ principalLevelFrame.isotIn (D := D) ρ C π, O i x ∈ principalLevelFrame.isotIn (D := D) ρ C π) → ∀ x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, principalLevelFrame.isotIn (D := D) ρ C π, (∀ i, O i x = 0) → x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, (principalLevelFrame.isotIn (D := D) ρ C π ⊓ ⨅ i, LinearMap.ker (O i)) := by
  first | exact @GlobalTheory.decomp_kernels_isotIn | exact GlobalTheory.decomp_kernels_isotIn | (intros; apply GlobalTheory.decomp_kernels_isotIn <;> assumption)
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
theorem irr_le_isotIn {D : D7} {n : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
    (ρ : GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A)
    (h7 : ∀ x ∈ C, ∃ N : ℕ, 0 < N ∧ ∀ κ, Cong D.host.E n N κ → ρ κ x = x)
    (W : Submodule ℂ A) (hWC : W ≤ C) (hW0 : W ≠ ⊥) (hWs : ∀ h, ∀ x ∈ W, ρ h x ∈ W)
    (hWi : ∀ W' ≤ W, (∀ h, ∀ x ∈ W', ρ h x ∈ W') → W' = ⊥ ∨ W' = W) :
    ∃ π : FinTyp D.host.E n, W ≤ isotIn (D := D) ρ C π := by
  classical
  obtain ⟨s₀, hs₀, hs₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ A, l s₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hs₀0 ((Module.forall_dual_apply_eq_zero_iff ℂ s₀).1 hcon)
  let m : A →ₗ[ℂ] (GAf D.host.E n → ℂ) :=
    { toFun := fun a g => l (ρ g a)
      map_add' := fun a b => by funext g; simp
      map_smul' := fun c a => by funext g; simp }
  have hm : ∀ h a, m (ρ h a) = rt D.host.E n h (m a) := by
    intro h a
    funext g
    show l (ρ g (ρ h a)) = l (ρ (g * h) a)
    rw [map_mul, Module.End.mul_apply]
  let mW : W →ₗ[ℂ] (GAf D.host.E n → ℂ) := m ∘ₗ W.subtype
  have hmW : ∀ w : W, mW w = m w := fun w => rfl
  have hinj : Function.Injective mW := by
    rw [← LinearMap.ker_eq_bot]
    have hK's : ∀ h, ∀ x ∈ (LinearMap.ker mW).map W.subtype, ρ h x ∈ (LinearMap.ker mW).map W.subtype := by
      rintro h _ ⟨w, hw, rfl⟩
      refine ⟨⟨ρ h w, hWs h w w.2⟩, ?_, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hw ⊢
      rw [hmW] at hw
      show m (ρ h w) = 0
      rw [hm, hw, map_zero]
    rcases hWi _ (Submodule.map_subtype_le _ _) hK's with h | h
    · rw [eq_bot_iff]
      intro w hw
      have : (w : A) ∈ (LinearMap.ker mW).map W.subtype := ⟨w, hw, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext this)
    · exfalso
      have : s₀ ∈ (LinearMap.ker mW).map W.subtype := by rw [h]; exact hs₀
      obtain ⟨w, hw, hw'⟩ := this
      have h1 : mW w 1 = 0 := by rw [LinearMap.mem_ker.1 hw]; rfl
      apply hl
      rw [← hw']
      have : mW w 1 = l (ρ 1 w) := rfl
      rw [this, map_one, Module.End.one_apply] at h1
      exact h1
  let e := LinearEquiv.ofInjective mW hinj
  have he : ∀ w : W, ((e w : LinearMap.range mW) : GAf D.host.E n → ℂ) = m w := fun w => rfl
  let π : FinTyp D.host.E n :=
    { S := LinearMap.range mW
      stable := by
        rintro h _ ⟨w, rfl⟩
        exact ⟨⟨ρ h w, hWs h w w.2⟩, (hm h w)⟩
      smooth := by
        rintro _ ⟨w, rfl⟩
        obtain ⟨N, hN, hfix⟩ := h7 w (hWC w.2)
        exact ⟨N, hN, fun κ hκ => by rw [hmW, ← hm, hfix κ hκ]⟩
      ne := by
        intro h
        have : mW ⟨s₀, hs₀⟩ ∈ LinearMap.range mW := ⟨_, rfl⟩
        rw [h, Submodule.mem_bot] at this
        exact hs₀0 (congrArg Subtype.val (hinj (this.trans (map_zero mW).symm)))
      irr := by
        intro S' hS' hst
        have hW's : ∀ h, ∀ x ∈ (S'.comap mW).map W.subtype, ρ h x ∈ (S'.comap mW).map W.subtype := by
          rintro h _ ⟨w, hw, rfl⟩
          refine ⟨⟨ρ h w, hWs h w w.2⟩, ?_, rfl⟩
          show m (ρ h w) ∈ S'
          rw [hm]
          exact hst h _ hw
        rcases hWi _ (Submodule.map_subtype_le _ _) hW's with h | h
        · left
          rw [eq_bot_iff]
          intro f hf
          obtain ⟨w, rfl⟩ := hS' hf
          have : (w : A) ∈ (S'.comap mW).map W.subtype := ⟨w, hf, rfl⟩
          rw [h, Submodule.mem_bot] at this
          have : w = 0 := Subtype.ext this
          rw [this, map_zero]
          exact Submodule.zero_mem _
        · right
          refine le_antisymm hS' ?_
          rintro _ ⟨w, rfl⟩
          have : (w : A) ∈ (S'.comap mW).map W.subtype := by rw [h]; exact w.2
          obtain ⟨w', hw', he'⟩ := this
          have : w' = w := Subtype.ext he'
          rw [← this]
          exact hw' }
  let Φ : π.S →ₗ[ℂ] A := W.subtype ∘ₗ (e.symm : LinearMap.range mW →ₗ[ℂ] W)
  have hΦe : ∀ w : W, Φ (e w) = w := fun w => by simp [Φ]
  have hΦeq : IsEqvA ρ π Φ := by
    intro h f
    obtain ⟨w, rfl⟩ := e.surjective f
    have : (⟨rt D.host.E n h ((e w : LinearMap.range mW) : GAf D.host.E n → ℂ), π.stable h _ (e w).2⟩ : π.S) =
        e ⟨ρ h w, hWs h w w.2⟩ := by
      apply Subtype.ext
      show rt D.host.E n h (m w) = m (ρ h w)
      exact (hm h w).symm
    rw [this, hΦe, hΦe]
  have hrange : LinearMap.range Φ ≤ C := by
    rintro _ ⟨f, rfl⟩
    exact hWC (e.symm f).2
  refine ⟨π, fun x hx => ?_⟩
  have hle : LinearMap.range Φ ≤ isotIn (D := D) ρ C π :=
    le_iSup₂ (f := fun (Φ : π.S →ₗ[ℂ] A) (_ : IsEqvA ρ π Φ ∧ LinearMap.range Φ ≤ C) => LinearMap.range Φ)
      Φ ⟨hΦeq, hrange⟩
  exact hle ⟨e ⟨x, hx⟩, hΦe _⟩
end GlobalTheory.SpanIsot
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.SpanIsot
open Formalism.L2.NG Formalism.AUTREP Formalism.IndefR.principalLevelFrame
theorem span_isotIn : ∀ (D : D7) (n : ℕ) (A : Type) [AddCommGroup A] [Module ℂ A] (ρ : Formalism.AUTREP.GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A) (B : A → A → ℂ), (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z) → (∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x)) → (∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) → (∀ h, ∀ x ∈ C, ρ h x ∈ C) → (∀ h, ∀ x ∈ C, ∀ y ∈ C, B (ρ h x) (ρ h y) = B x y) → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {x | x ∈ C ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x})) → (∀ x ∈ C, ∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x) → ∀ x ∈ C, x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, principalLevelFrame.isotIn (D := D) ρ C π := by
  intro D n A _ _ ρ C B h1 h2 h3 h4 h5 h6 h7 x hx
  obtain ⟨N, hN, hxN⟩ := h7 x hx
  let core := GlobalTheory.IsotOrth.coreOf C B h1 h2 h3
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  let ρC := GlobalTheory.IsotOrth.rhoC ρ C h4
  have hρC : ∀ g (c : C), ((ρC g c : C) : A) = ρ g c := fun g c => rfl
  have hunit : ∀ g (x y : C), inner ℂ (ρC g x) (ρC g y) = inner ℂ x y := fun g x y => h5 g x x.2 y y.2
  let F : Submodule ℂ C := fixN ρC N
  haveI := h6 N hN
  let ι : F →ₗ[ℂ] ↥(Submodule.span ℂ {x | x ∈ C ∧ ∀ κ, Cong D.host.E n N κ → ρ κ x = x}) :=
    (C.subtype.comp F.subtype).codRestrict _ (fun w => Submodule.subset_span ⟨w.1.2, fun κ hκ => by
      have := congrArg Subtype.val (w.2 κ hκ)
      exact this⟩)
  have hι : Function.Injective ι := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  haveI : FiniteDimensional ℂ F := FiniteDimensional.of_injective ι hι
  have hF : ∀ v, v ∈ F ↔ ∀ k ∈ GlobalTheory.IsotOrth.congSub D.host.E n N, ρC k v = v := fun v => Iff.rfl
  have horb : ∀ y : C, ((fun k => ρC k y) '' (GlobalTheory.IsotOrth.congSub D.host.E n N : Set (GAf D.host.E n))).Finite := by
    intro y
    obtain ⟨N', hN', hy⟩ := h7 y y.2
    refine (GlobalTheory.IsotOrth.orbit_finite ρC hN' y (fun κ hκ => Subtype.ext (hy κ hκ))).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk.1, rfl⟩
  have hmem := mem_sSup_irr ρC hunit _ F hF horb ⟨x, hx⟩ (fun κ hκ => Subtype.ext (hxN κ hκ))
  have hle : sSup {W | IrrSub ρC W} ≤
      (⨆ π : FinTyp D.host.E n, isotIn (D := D) ρ C π).comap C.subtype := by
    refine sSup_le fun W hW => ?_
    rw [← Submodule.map_le_iff_le_comap]
    obtain ⟨hW0, hWs, hWi⟩ := hW
    obtain ⟨π, hπ⟩ := irr_le_isotIn ρ C h7 (W.map C.subtype) (Submodule.map_subtype_le _ _)
      (by
        intro h
        obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
        have : ((w : C) : A) ∈ W.map C.subtype := ⟨w, hw, rfl⟩
        rw [h, Submodule.mem_bot] at this
        exact hw0 (Subtype.ext this))
      (by
        rintro h _ ⟨w, hw, rfl⟩
        exact ⟨ρC h w, hWs h w hw, rfl⟩)
      (by
        intro W' hW'W hW's
        have hs : Stab ρC (W'.comap C.subtype) := fun g c hc => by
          show ((ρC g c : C) : A) ∈ W'
          rw [hρC]
          exact hW's g _ hc
        have hle' : W'.comap C.subtype ≤ W := by
          intro c hc
          obtain ⟨w, hw, e⟩ := hW'W hc
          have : w = c := Subtype.ext e
          rw [← this]
          exact hw
        rcases hWi _ hle' hs with h | h
        · left
          rw [eq_bot_iff]
          intro a ha
          obtain ⟨w, _, rfl⟩ := hW'W ha
          have : w ∈ W'.comap C.subtype := ha
          rw [h, Submodule.mem_bot] at this
          rw [Submodule.mem_bot, this]
          rfl
        · right
          refine le_antisymm hW'W ?_
          rintro _ ⟨w, hw, rfl⟩
          have : w ∈ W'.comap C.subtype := by rw [h]; exact hw
          exact this)
    exact hπ.trans (le_iSup (fun π : FinTyp D.host.E n => isotIn (D := D) ρ C π) π)
  exact hle hmem
end GlobalTheory.SpanIsot
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.smooth_admissible_unitary_mem_sup_isotypic_parts : ∀ (D : D7) (n : ℕ) (A : Type) [AddCommGroup A] [Module ℂ A] (ρ : Formalism.AUTREP.GAf D.host.E n →* Module.End ℂ A) (C : Submodule ℂ A) (B : A → A → ℂ), (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z) → (∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x)) → (∀ x ∈ C, x ≠ 0 → 0 < (B x x).re) → (∀ h, ∀ x ∈ C, ρ h x ∈ C) → (∀ h, ∀ x ∈ C, ∀ y ∈ C, B (ρ h x) (ρ h y) = B x y) → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {x | x ∈ C ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x})) → (∀ x ∈ C, ∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E n N κ → ρ κ x = x) → ∀ x ∈ C, x ∈ ⨆ π : Formalism.L2.NG.FinTyp D.host.E n, principalLevelFrame.isotIn (D := D) ρ C π := by
  first | exact @GlobalTheory.SpanIsot.span_isotIn | exact GlobalTheory.SpanIsot.span_isotIn | (intros; apply GlobalTheory.SpanIsot.span_isotIn <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.FinTypesRows
theorem isotL_span_orth : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (P : principalLevelFrame.RowPsi V D.R.r) (hF : D.host.F = maximalRealSubfield D.host.E) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) (e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), Inputs D → V.SigOK → IsInfFam θ → StdFrame hF P → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → (∃ (s : Finset (GA D V)) (c : GA D V → ℂ), (∀ g ∈ s, g ∈ GfC V) ∧ e = ∑ g ∈ s, c g • principalLevelFrame.rtA g) → (⨆ π, principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π) = goodPart θ M (levS V β L) (levChi V β L) e ∧ ∀ π π', ¬ π.Iso π' → ∀ x ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π, ∀ y ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π', ipM M μ 𝓕 x y = 0 := by
  intro D V S θ M P hF β L e μ 𝓕 hI hV hθ hStd hμ h𝓕 he
  have hc : principalLevelFrame.CongConj D.host.E D.R.r := GlobalTheory.T.unitary_congruence_conj_contains_congruence D.host.E D.R.r
  obtain ⟨hsesq, hherm, hpos⟩ := minf_sesq (θ := θ) (M := M) μ 𝓕 P hI.schur hV hθ hμ h𝓕
  have hstab : ∀ h, ∀ x ∈ principalLevelFrame.Minf θ P M, principalLevelFrame.actM P M h x ∈ principalLevelFrame.Minf θ P M :=
    fun h x hx => minf_stable P hc h hx
  have hinv := GlobalTheory.T.schur_pairing_invariant_under_standard_group D V S θ M D.R.r P μ 𝓕 hI.schur hV hθ hμ h𝓕
  have hadm := minf_adm (M := M) P hI.hc hV hθ (levN_open P hStd)
  have hsm : ∀ x ∈ principalLevelFrame.Minf θ P M, ∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E D.R.r N κ → principalLevelFrame.actM P M κ x = x :=
    fun x hx => minf_smooth P hx
  have horth := GlobalTheory.IsotOrth.isotIn_orthogonal D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕)
    hsesq hherm hpos hstab hinv hadm
  refine ⟨le_antisymm (iSup_le fun π => inf_le_left) ?_, fun π π' hne x hx y hy => horth π π' hne x hx.2 y hy.2⟩
  intro T hT
  have hTm := (mem_goodPart θ M (levS V β L) (levChi V β L) e T).1 hT

  obtain ⟨N0, hN0, h0⟩ := levOK_levS P hStd β L
  have hTC : T ∈ principalLevelFrame.Minf θ P M := by
    refine mem_Minf_of P hN0 ?_
    have hl := principalLevelFrame.mult_lev hTm.1
    rw [GlobalTheory.MultMem.mem_mult_iff]
    rw [GlobalTheory.MultMem.mem_mult_iff] at hTm
    exact isMultMap_relevel hTm.1 fun v k hk g => by
      obtain ⟨κ, hκ, rfl⟩ := hk
      rw [hl v _ (h0 κ hκ).1 g, (h0 κ hκ).2]

  let O : Option (levS V β L) → MMap M →ₗ[ℂ] MMap M := fun i => match i with
    | none => postOn M e - LinearMap.id
    | some k => postOn M (principalLevelFrame.rtA k.1) - levChi V β L k.1 • LinearMap.id
  have hJf : ∀ k ∈ levS V β L, k ∈ GfC V := fun k hk => hk.1
  have hrt : ∀ π, ∀ k ∈ GfC V, ∀ x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π,
      postOn M (principalLevelFrame.rtA k) x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π := by
    intro π k hk x hx
    obtain ⟨h, rfl⟩ := P.onto k hk
    exact isotIn_stable _ _ π h hx
  obtain ⟨s, c, hs, rfl⟩ := he
  have hpres : ∀ i π, ∀ x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π,
      O i x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π := by
    intro i π x hx
    rcases i with _ | k
    · show postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) x - x ∈ _
      refine Submodule.sub_mem _ ?_ hx
      have : postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) x = ∑ g ∈ s, c g • postOn M (principalLevelFrame.rtA g) x := by
        apply MultilinearMap.ext
        intro v
        simp [postOn_apply, LinearMap.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (hrt π g (hs g hg) x hx)
    · show postOn M (principalLevelFrame.rtA k.1) x - levChi V β L k.1 • x ∈ _
      exact Submodule.sub_mem _ (hrt π k.1 (hJf k.1 k.2) x hx) (Submodule.smul_mem _ _ hx)
  have hTO : ∀ i, O i T = 0 := by
    intro i
    rcases i with _ | k
    · show postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) T - T = 0
      rw [sub_eq_zero]
      apply MultilinearMap.ext
      intro v
      exact hTm.2 v
    · show postOn M (principalLevelFrame.rtA k.1) T - levChi V β L k.1 • T = 0
      rw [sub_eq_zero]
      apply MultilinearMap.ext
      intro v
      funext g
      exact principalLevelFrame.mult_lev hTm.1 v k.1 k.2 g
  have hspan := GlobalTheory.T.smooth_admissible_unitary_mem_sup_isotypic_parts D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕) hsesq hherm hpos hstab hinv
    hadm hsm T hTC
  have hdec := GlobalTheory.T.kernel_vector_sum_of_isotypic_pieces D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕) hsesq hherm hpos horth
    (Option (levS V β L)) O hpres T hspan hTO
  have hle : (⨆ π : Formalism.L2.NG.FinTyp D.host.E D.R.r,
      (principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π ⊓ ⨅ i, LinearMap.ker (O i))) ≤
      ⨆ π, principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) (∑ g ∈ s, c g • principalLevelFrame.rtA g) π := by
    refine iSup_mono fun π => ?_
    rintro y ⟨hy, hyO⟩
    refine ⟨?_, hy⟩
    have hyO' : ∀ i, O i y = 0 := fun i => (Submodule.mem_iInf _).1 hyO i
    have hyC := isotIn_le _ _ π hy
    change y ∈ goodPart θ M (levS V β L) (levChi V β L) (∑ g ∈ s, c g • principalLevelFrame.rtA g)
    rw [mem_goodPart]
    refine ⟨mult_of_minf P hyC fun v k hk g => ?_, fun v => ?_⟩
    · have := congrFun (congrArg (fun T : MMap M => T v) (sub_eq_zero.1 (hyO' (some ⟨k, hk⟩)))) g
      exact this
    · have := congrArg (fun T : MMap M => T v) (sub_eq_zero.1 (hyO' none))
      exact this
  exact hle hdec
end GlobalTheory.FinTypesRows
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (P : principalLevelFrame.RowPsi V D.R.r) (hF : D.host.F = maximalRealSubfield D.host.E) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) (e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), Inputs D → V.SigOK → IsInfFam θ → StdFrame hF P → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → (∃ (s : Finset (GA D V)) (c : GA D V → ℂ), (∀ g ∈ s, g ∈ GfC V) ∧ e = ∑ g ∈ s, c g • principalLevelFrame.rtA g) → (⨆ π, principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π) = goodPart θ M (levS V β L) (levChi V β L) e ∧ ∀ π π', ¬ π.Iso π' → ∀ x ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π, ∀ y ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π', ipM M μ 𝓕 x y = 0 := by
  first | exact @GlobalTheory.FinTypesRows.isotL_span_orth | exact GlobalTheory.FinTypesRows.isotL_span_orth | (intros; apply GlobalTheory.FinTypesRows.isotL_span_orth <;> assumption)
