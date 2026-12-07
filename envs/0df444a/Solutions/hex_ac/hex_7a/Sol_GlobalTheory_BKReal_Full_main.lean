-- Prove2me | solution 1 for GlobalTheory.BKReal.Full.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:59.742898+00:00
-- url     : https://prove2.me/submissions/d497615f-0229-43ca-9b3f-30676e9acd54

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFullFaithfulnessLatticeMorphism
import Theorems.hex_e2.hex_b9.Thm_GlobalTheory_BKReal_Full_kappa_latZ
import Theorems.hex_29.hex_5e.Thm_GlobalTheory_BKReal_Full_exists_isMapOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per Matrix
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.Full
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.BKReal.Full
theorem _root_.solution (BS : GlobalTheory.Published.BhattScholzeCrystallineLattices) (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a]
    [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
    [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
    (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : PhiMod O K l e a ι) (Q : PhiMod O K l e a κ) (T T' : Lat a O K ϖ)
    (I : Ident t ϖ P T) (I' : Ident t ϖ Q T') (H : IsBK I) (H' : IsBK I') (f : LatHom T.L T'.L) :
    ∃ F, IsMapOf I I' f F := by
  let _ := zlLat T
  let _ := zlLat T'
  obtain ⟨E, j, hE, h⟩ := H
  obtain ⟨E', j', hE', h'⟩ := H'
  obtain ⟨u, hu, -⟩ := (BS l (ϖ.field a) _ _ (isAinf_ainfObj _)).2 _ _ _ _ E E' j j' hE hE' (latZ f)
    fun g x => Subtype.ext (f.equiv g x)
  refine exists_isMapOf I I' f fun m hm => (h' _).1 ?_
  obtain ⟨x, hx⟩ := (h _).2 ⟨m, hm, rfl⟩
  refine ⟨u.u _ x, ?_⟩
  rw [hx, ← u.u_tr, hu]
  exact (kappa_latZ f _).symm
end GlobalTheory.BKReal.Full
