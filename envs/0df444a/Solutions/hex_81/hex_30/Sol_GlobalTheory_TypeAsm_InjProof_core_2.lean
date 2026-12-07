-- Prove2me | solution 2 for GlobalTheory.TypeAsm.InjProof.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:31:19.590413+00:00
-- url     : https://prove2.me/submissions/3ce38fbb-7055-45cd-b5ec-732f420ddc61

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Theorems.hex_b1.hex_4c.Thm_GlobalTheory_TypeAsm_InjProof_X_map
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_fix_X
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_TypeAsm_InjProof_B_sw
import Theorems.hex_97.hex_d7.Thm_GlobalTheory_TypeAsm_InjProof_isotropicSpan_first_le_framePairSpace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_TypeAsm_InjProof_isotropicSpan_second_le_framePairSpace
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_TypeAsm_InjProof_lastVector_first_mem_framePairSpace
import Theorems.hex_24.hex_84.Thm_GlobalTheory_TypeAsm_InjProof_lastVector_second_mem_framePairSpace
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.TypeAsm.InjProof
theorem _root_.solution (F G₁ G₂ : FlagD H r) (γ n n' a : V ≃ₗ[K] V)
    (hG₁ : ∀ c, G₁.e c = γ (F.e c)) (hG₂ : ∀ c, G₂.e c = n (γ (a (n' (F.e c)))))
    (hn : ∀ x y, H.B (n x) (n y) = H.B x y)
    (hnX : ∀ x ∈ F.X, n x ∈ F.X) (hnP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n x - x ∈ F.X)
    (hnsX : ∀ x ∈ F.X, n.symm x ∈ F.X)
    (hnsP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n.symm x - x ∈ F.X)
    (hn'X : ∀ x ∈ F.X, n' x ∈ F.X) (hn'P : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n' x - x ∈ F.X)
    (hn'sX : ∀ x ∈ F.X, n'.symm x ∈ F.X)
    (ha : ∀ c, a (F.e c) = F.e c)
    (hI : ∀ x ∈ F.X, (∀ v ∈ V0 F G₁, H.B v x = 0) → x ∈ G₁.X)
    {v p y₁ y₂ : V} (hv : ∀ c, H.B (F.e c) v = 0) (hp : ∀ c, H.B (F.e c) p = 0)
    (hy₁ : y₁ ∈ wSp F G₁) (hy₁p : y₁ - p ∈ F.X) (hy₁v : y₁ - γ v ∈ G₁.X)
    (hy₂ : y₂ ∈ wSp F G₂) (hy₂p : y₂ - p ∈ F.X) (hy₂v : y₂ - n (γ (a (n' v))) ∈ G₂.X) :
    a v - v ∈ F.X := by
  set g₂ : V ≃ₗ[K] V := ((n'.trans a).trans γ).trans n with hg₂
  have hg₂a : ∀ x, g₂ x = n (γ (a (n' x))) := fun x => rfl
  have hX₁ : G₁.X = F.X.map (γ : V →ₗ[K] V) := X_map γ hG₁
  have hX₂ : G₂.X = F.X.map (g₂ : V →ₗ[K] V) := X_map g₂ (fun c => by rw [hg₂a]; exact hG₂ c)
  have hafX : ∀ x ∈ F.X, a x = x := fun x hx => fix_X (a : V →ₗ[K] V) ha hx

  have hnγX : ∀ x ∈ F.X, n (γ x) ∈ G₂.X := by
    intro x hx
    rw [hX₂]
    refine Submodule.mem_map.2 ⟨n'.symm x, hn'sX x hx, ?_⟩
    change g₂ (n'.symm x) = n (γ x)
    rw [hg₂a, LinearEquiv.apply_symm_apply, hafX x hx]
  have hzP : ∀ b : Fin r, H.B (F.e b.castSucc) F.z = 0 := fun b => F.zperp b
  have hnV0 : ∀ u ∈ V0 F G₁, n u ∈ V0 F G₂ := by
    intro u hu
    have hle : V0 F G₁ ≤ (V0 F G₂).comap (n : V →ₗ[K] V) := by
      refine sup_le (sup_le ?_ ?_) (Submodule.span_le.2 ?_)
      · intro x hx; exact isotropicSpan_first_le_framePairSpace (hnX x hx)
      · intro x hx
        rw [hX₁] at hx
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
        exact isotropicSpan_second_le_framePairSpace (hnγX y hy)
      · rintro x (rfl | rfl)
        · change n F.z ∈ V0 F G₂
          have : n F.z = F.z + (n F.z - F.z) := by abel
          rw [this]
          exact Submodule.add_mem _ (lastVector_first_mem_framePairSpace F G₂) (isotropicSpan_first_le_framePairSpace (hnP _ hzP))
        · change n (G₁.z) ∈ V0 F G₂
          have hx0 : n' F.z - F.z ∈ F.X := hn'P _ hzP
          have hz2 : G₂.z = n (γ F.z) + n (γ (n' F.z - F.z)) := by
            rw [FlagD.z, hG₂, ← map_add, ← map_add]
            congr 2
            have : n' (F.e (Fin.last r)) = F.z + (n' F.z - F.z) := by rw [FlagD.z]; abel
            rw [this, map_add, hafX _ hx0]
            have : a F.z = F.z := ha (Fin.last r)
            rw [this]
          have h1 : G₁.z = γ F.z := hG₁ (Fin.last r)
          rw [h1]
          have : n (γ F.z) = G₂.z - n (γ (n' F.z - F.z)) := by rw [hz2]; abel
          rw [this]
          exact Submodule.sub_mem _ (lastVector_second_mem_framePairSpace F G₂) (isotropicSpan_second_le_framePairSpace (hnγX _ hx0))
    exact hle hu

  rw [hX₁] at hy₁v
  obtain ⟨x₁, hx₁, hx₁e⟩ := Submodule.mem_map.1 hy₁v
  rw [hX₂] at hy₂v
  obtain ⟨x₂, hx₂, hx₂e⟩ := Submodule.mem_map.1 hy₂v
  have hvP : ∀ b : Fin r, H.B (F.e b.castSucc) v = 0 := fun b => hv _
  have hx'' : n' v - v + n' x₂ ∈ F.X := Submodule.add_mem _ (hn'P v hvP) (hn'X x₂ hx₂)
  have hy₂' : n.symm y₂ = γ (a v + (n' v - v + n' x₂)) := by
    have e1 : y₂ = g₂ (v + x₂) := by
      rw [map_add]; change y₂ = n (γ (a (n' v))) + g₂ x₂
      rw [show g₂ x₂ = (g₂ : V →ₗ[K] V) x₂ from rfl, hx₂e]; abel
    rw [e1, hg₂a, LinearEquiv.symm_apply_apply]
    congr 1
    have e2 : n' (v + x₂) = v + (n' v - v + n' x₂) := by rw [map_add]; abel
    rw [e2, map_add, hafX _ hx'']
  have hy₁' : y₁ = γ (v + x₁) := by
    rw [map_add]; change y₁ = γ v + (γ : V →ₗ[K] V) x₁
    rw [hx₁e]; abel

  set d := y₁ - n.symm y₂ with hd
  have hdX : d ∈ F.X := by
    have e : d = (y₁ - p) - n.symm (y₂ - p) - (n.symm p - p) := by rw [hd, map_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hy₁p (hnsX _ hy₂p)) (hnsP p (fun b => hp _))
  have hdP : ∀ u ∈ V0 F G₁, H.B u d = 0 := by
    intro u hu
    have h1 : H.B u y₁ = 0 := B_sw ((mem_perp_iff H _ _).1 hy₁ u hu)
    have h2 : H.B u (n.symm y₂) = 0 := by
      have := hn u (n.symm y₂)
      rw [LinearEquiv.apply_symm_apply] at this
      rw [← this]
      exact B_sw ((mem_perp_iff H _ _).1 hy₂ _ (hnV0 u hu))
    rw [hd, map_sub, h1, h2, sub_zero]
  have hdG := hI d hdX hdP
  rw [hX₁] at hdG
  obtain ⟨x₃, hx₃, hx₃e⟩ := Submodule.mem_map.1 hdG
  have e3 : γ x₃ = γ (v + x₁ - (a v + (n' v - v + n' x₂))) := by
    change (γ : V →ₗ[K] V) x₃ = _
    rw [hx₃e, hd, hy₂', hy₁', map_sub]
  have e4 := γ.injective e3
  have e5 : a v - v = x₁ - (n' v - v + n' x₂) - x₃ := by rw [e4]; abel
  rw [e5]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hx₁ hx'') hx₃
end GlobalTheory.TypeAsm.InjProof
