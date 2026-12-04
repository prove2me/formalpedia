-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_face_decomposition_e6e454c7_repair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T18:06:05.388759+00:00
-- url     : https://prove2.me/submissions/5914e0f0-9bfb-4561-9bdb-1b61ef6c59b4

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Theorems.hex_29.hex_30.Thm_WilliamsonShmoys_planar_facial_count__p2m_6cba1714_c930_4f88_92aa_317652cac9b2_a1

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (P : SimpleGraph V)
    (hP : WilliamsonShmoys.HasPlanarDrawingOn P)
    (hPMax : ∀ Q : SimpleGraph V,
      WilliamsonShmoys.HasPlanarDrawingOn Q →
      P.edgeSet ⊆ Q.edgeSet → Q.edgeSet = P.edgeSet)
    (hCard : 3 ≤ Fintype.card V) :
    ∃ f : ℕ,
      Fintype.card V + f = P.edgeSet.ncard + 2 ∧
      3 * f = 2 * P.edgeSet.ncard := by
  first
  | exact (WilliamsonShmoys.planar_facial_count__p2m_6cba1714_c930_4f88_92aa_317652cac9b2_a1 P hP (fun J => (fun hh1 => (fun hh2 => (((hPMax J) hh2) hh1)))) hCard)
  | (intros; exact (WilliamsonShmoys.planar_facial_count__p2m_6cba1714_c930_4f88_92aa_317652cac9b2_a1 P hP (fun J => (fun hh1 => (fun hh2 => (((hPMax J) hh2) hh1)))) hCard))
  | (apply WilliamsonShmoys.planar_facial_count__p2m_6cba1714_c930_4f88_92aa_317652cac9b2_a1 <;> first | assumption | infer_instance)
