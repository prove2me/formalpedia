-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.adicTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:06.381997+00:00
-- url     : https://prove2.me/submissions/40a13e26-6002-44d4-811c-158ef89f57a0

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Theorems.hex_a8.hex_da.Thm_UpperTheory_Gal_KunnethLefschetz_sumQ
import Theorems.hex_0f.hex_f7.Thm_UpperTheory_Gal_KunnethLefschetz_dual_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution (hR : RingL) (h1 : ProjBC) (h2 : SumCl) (h3 : SumBC) (h4 : GeomPb) (h5 : SumHl) (h6 : PiBC) (h7 : DualSum)
    (h8 : Perm) (h9 : IntFun) (h10 : CupEx) : AdicTop := by
  intro hI hQ hS l _ K G hG hC hGeo
  have hcomp : ∀ M, G M → ∃ (r : ℕ) (P : Fin r → Model l K) (d : Fin r → ℕ) (u : ∀ a, (P a).X ⟶ M.X)
      (hu : ∀ a, u a ≫ M.p = (P a).p), (∀ a, G (P a) ∧ (P a).Conn (d a)) ∧
      ∀ (j : ℕ) (v : M.V j), (∀ a, Model.pullV (u a) (hu a) j v = 0) → v = 0 := fun M hM => by
    obtain ⟨r, P, d, u, hu, hs, hP⟩ := hC M hM
    refine ⟨r, P, d, u, hu, hP, fun j v hv => ?_⟩
    have hb := sumQ (l := l) h5 h6 hS _ (h3 _ u _ _ (fun a => h4 l K (P a) M (u a) (hu a)) hs) (j : ℤ)
    exact hb.1 (funext fun a => (hv a).trans (map_zero _).symm)
  have hfin : ∀ M, G M → ∀ d, M.Conn d → ∀ n : ℕ, FiniteDimensional ℚ_[l] (M.V n) := fun M hM d hd n => by
    obtain ⟨r, Y, j, hj, hY, -⟩ := hGeo M hM d hd
    have := fun s => (dual_comp h1 h2 hQ M (hG M hM) d hd j hj hY s).1 (n : ℤ)
    exact FiniteDimensional.of_injective (LinearMap.pi fun s => pb l (j s) (n : ℤ)) (sumQ h5 h6 hS j hj n).1
  refine ⟨fun M _ _ x y => h10 hI.a11 l K M x y, fun M hM n => ?_, fun M hM d hd => ?_, hcomp⟩
  · obtain ⟨r, P, d, u, hu, hP, h⟩ := hcomp M hM
    have := fun a => hfin (P a) (hP a).1 (d a) (hP a).2 n
    exact FiniteDimensional.of_injective (LinearMap.pi fun a => Model.pullV (u a) (hu a) n)
      ((injective_iff_map_eq_zero _).2 fun v hv => h n v fun a => congrFun hv a)
  · obtain ⟨r, Y, j, hj, hY, hπ, ht⟩ := hGeo M hM d hd
    have hD := dual_comp h1 h2 hQ M (hG M hM) d hd j hj hY
    have hb := sumQ (l := l) h5 h6 hS j hj
    refine ⟨fun i hi => ⟨fun x y => (hb i).1 (funext fun s => ((hD s).2.1 i (by omega)).elim _ _)⟩, fun a b hab => ?_⟩
    have hw : (a : ℤ) + (b : ℤ) = ((a + b : ℕ) : ℤ) := by push_cast; rfl
    obtain ⟨g, hg, hsp, hf⟩ := h7 l (hR hI l) j d hb hD a b _ hw (by omega)
    refine ⟨r, g, hsp, fun s s' => ?_, h9 hI.a11 l K M (hR hI l) a b r g hw hf⟩
    obtain ⟨σ, θ, e⟩ := ht s' s
    obtain ⟨π, θ', e'⟩ := hπ σ
    have hs : π s' = s := by
      by_contra hne
      have := hY s'
      obtain ⟨y⟩ : Nonempty (Y s') := inferInstance
      refine Set.disjoint_left.1 (hj.2.2 _ _ hne) ⟨(θ' s').hom y, rfl⟩ ⟨θ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← e, e' s']
    obtain ⟨z, hz, h⟩ := h8 l j _ (hb _).1 g hg _ π θ' e' s'
    rw [hs] at h
    exact ⟨σ, z, hz, h⟩
end UpperTheory.Gal.KunnethLefschetz
