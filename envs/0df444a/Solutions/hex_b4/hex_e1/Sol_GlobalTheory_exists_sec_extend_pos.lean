-- Prove2me | solution 1 for GlobalTheory.exists_sec_extend_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:07:22.388865+00:00
-- url     : https://prove2.me/submissions/dcfa0995-922d-4e36-a3ea-b4ce31d8e6b7

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_8d.hex_1d.Thm_GlobalTheory_sec_extend_of_nonzeroLocus
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
private theorem hom_mul_eq_mul_of_eq_mul {R R' S : CommRingCat} (φ : R ⟶ S) (ψ : R' ⟶ S) (x y : R) (x' y' : R')
    (G₁ G₂ : S) (hx : φ.hom x = G₁ * ψ.hom x') (hy : φ.hom y = G₂ * ψ.hom y') :
    φ.hom (x * y) = (G₁ * G₂) * ψ.hom (x' * y') := by
  rw [map_mul, map_mul, hx, hy]
  ring
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
namespace GlobalTheory
theorem _root_.solution {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] {L : LB X} (hL : L.IsLB)
    {N : ℕ} (s : H0 L N) (a : Γ(X, nonzeroLocus s)) :
    ∃ (m : ℕ) (t : H0 L (N * m)), 1 ≤ m ∧ ∀ (x : X) (i : L.ι), x ∈ nonzeroLocus s → x ∈ L.U i →
      gs (𝟙 X) x _ (t.f fun _ => i) = gs (𝟙 X) x _ (s.f fun _ => i) ^ m * gs (𝟙 X) x _ a := by
  obtain ⟨m, t, ht⟩ := (sec_extend_of_nonzeroLocus X L hL N s).1 a
  refine ⟨m + 1, ⟨fun j => s.f j * @id Γ(X, (L.LinComb (fun _ : Fin 1 => 𝟙 X) fun _ => (N : ℤ)).U j) (t.f j), fun i j => ?_⟩, by omega, fun x i hx hi => ?_⟩
  · have hc : ((N * (m + 1) : ℕ) : ℤ) = (N : ℤ) + ((N * m : ℕ) : ℤ) := by push_cast; ring
    have key := hom_mul_eq_mul_of_eq_mul _ _ (s.f i) (t.f i) (s.f j) (t.f j) _ _ (s.compat i j) (t.compat i j)
    refine key.trans (congrArg₂ (· * ·) ?_ rfl)
    dsimp only [LB.LinComb]
    rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, hc, zpow_add]
    exact (Units.val_mul _ _).symm
  · have hw : (𝟙 X) x ∈ (L.LinComb (fun _ : Fin 1 => 𝟙 X) fun _ => (N : ℤ)).U (fun _ => i) :=
      (mem_wchart_oneTerm (0 : Fin 1)).2 hi
    have e := gs_mul (𝟙 X) x _ hw (s.f fun _ => i) (t.f fun _ => i)
    have ht' : gs (𝟙 X) x ((L.LinComb (fun _ : Fin 1 => 𝟙 X) fun _ => (N : ℤ)).U (fun _ => i)) (t.f fun _ => i) =
        gs (𝟙 X) x ((L.LinComb (fun _ : Fin 1 => 𝟙 X) fun _ => (N : ℤ)).U (fun _ => i)) (s.f fun _ => i) ^ m *
          gs (𝟙 X) x _ a := ht x (fun _ => i) hx hi
    refine e.trans ?_
    rw [ht']
    ring
end GlobalTheory
