-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:25.051358+00:00
-- url     : https://prove2.me/submissions/40c25bbf-20fe-415d-99d1-649ac888993e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B1a_sub_91_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9908226 9908226) (.lf 10843011 11448317)) (.spT (.lf 9895830 9895830) (.lf 10832422 11437728))) (.spC (.lf 15719771 16620477) (.lf 15719771 16620477))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9883484 9883484) (.lf 10821864 11427443)) (.spT (.lf 9871188 9871188) (.lf 10811296 11411590))) (.spC (.lf 15689114 16589516) (.lf 15689114 16589516))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21239798 21239798) (.lf 23048868 24372544)) (.spT (.lf 21213129 21213129) (.lf 23026360 24350035))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9858940 9858940) (.lf 10795405 11398309)) (.spT (.lf 9846742 9846742) (.lf 10784852 11387756))) (.spC (.lf 15666054 16558071) (.lf 15666054 16558071))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9834592 9834592) (.lf 10774443 11372341)) (.spT (.lf 9822490 9822490) (.lf 10763911 11361809))) (.spC (.lf 15635634 16527350) (.lf 15635634 16527350))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21186735 21186735) (.lf 22995884 24321289)) (.spT (.lf 21160612 21160612) (.lf 22973362 24287505))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9810436 9810436) (.lf 12328383 12328383)) (.spT (.lf 9798431 9798431) (.lf 12316188 12316188))) (.spC (.lf 15627847 16511363) (.spT (.lf 14833945 14833945) (.lf 15627847 16503733)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9786472 9786472) (.lf 12304044 12304044)) (.spT (.lf 9774561 9774561) (.lf 12291951 12291951))) (.spC (.lf 15582329 16465395) (.lf 15582329 16465395))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21134759 21134759) (.lf 22962270 24255649)) (.spT (.lf 21109171 21109171) (.lf 22939802 24233181))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9762697 9762697) (.lf 12279910 12279910)) (.spT (.lf 9750880 9750880) (.lf 12267919 12267919))) (.spC (.lf 15559415 16443080) (.lf 15559415 16443080))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9739109 9739109) (.lf 12255979 12255979)) (.spT (.lf 9727385 9727385) (.lf 12244089 12244089))) (.spC (.spT (.lf 14772849 14772849) (.lf 15565217 16433299)) (.spT (.lf 14760794 14760794) (.lf 15557613 16425695)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_91_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21083846 21083846) (.lf 22917466 24210018)) (.spT (.lf 21058781 21058781) (.lf 22895064 24187616))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_91 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9908226 9908226) (.lf 10843011 11448317)) (.spT (.lf 9895830 9895830) (.lf 10832422 11437728))) (.spC (.lf 15719771 16620477) (.lf 15719771 16620477))) (.spT (.spC (.spT (.lf 9883484 9883484) (.lf 10821864 11427443)) (.spT (.lf 9871188 9871188) (.lf 10811296 11411590))) (.spC (.lf 15689114 16589516) (.lf 15689114 16589516)))) (.spC (.spT (.lf 21239798 21239798) (.lf 23048868 24372544)) (.spT (.lf 21213129 21213129) (.lf 23026360 24350035)))) (.spT (.spC (.spT (.spC (.spT (.lf 9858940 9858940) (.lf 10795405 11398309)) (.spT (.lf 9846742 9846742) (.lf 10784852 11387756))) (.spC (.lf 15666054 16558071) (.lf 15666054 16558071))) (.spT (.spC (.spT (.lf 9834592 9834592) (.lf 10774443 11372341)) (.spT (.lf 9822490 9822490) (.lf 10763911 11361809))) (.spC (.lf 15635634 16527350) (.lf 15635634 16527350)))) (.spC (.spT (.lf 21186735 21186735) (.lf 22995884 24321289)) (.spT (.lf 21160612 21160612) (.lf 22973362 24287505))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9810436 9810436) (.lf 12328383 12328383)) (.spT (.lf 9798431 9798431) (.lf 12316188 12316188))) (.spC (.lf 15627847 16511363) (.spT (.lf 14833945 14833945) (.lf 15627847 16503733)))) (.spT (.spC (.spT (.lf 9786472 9786472) (.lf 12304044 12304044)) (.spT (.lf 9774561 9774561) (.lf 12291951 12291951))) (.spC (.lf 15582329 16465395) (.lf 15582329 16465395)))) (.spC (.spT (.lf 21134759 21134759) (.lf 22962270 24255649)) (.spT (.lf 21109171 21109171) (.lf 22939802 24233181)))) (.spT (.spC (.spT (.spC (.spT (.lf 9762697 9762697) (.lf 12279910 12279910)) (.spT (.lf 9750880 9750880) (.lf 12267919 12267919))) (.spC (.lf 15559415 16443080) (.lf 15559415 16443080))) (.spT (.spC (.spT (.lf 9739109 9739109) (.lf 12255979 12255979)) (.spT (.lf 9727385 9727385) (.lf 12244089 12244089))) (.spC (.spT (.lf 14772849 14772849) (.lf 15565217 16433299)) (.spT (.lf 14760794 14760794) (.lf 15557613 16425695))))) (.spC (.spT (.lf 21083846 21083846) (.lf 22917466 24210018)) (.spT (.lf 21058781 21058781) (.lf 22895064 24187616)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B1a_sub_91_p0 c4_B1a_sub_91_p1) c4_B1a_sub_91_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B1a_sub_91_p3 c4_B1a_sub_91_p4) c4_B1a_sub_91_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B1a_sub_91_p6 c4_B1a_sub_91_p7) c4_B1a_sub_91_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B1a_sub_91_p9 c4_B1a_sub_91_p10) c4_B1a_sub_91_p11)))

private theorem c4_B1a_sub_92_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42273580 42273580) (.lf 46491324 49227008)) (.spT (.lf 42126208 42126208) (.lf 46332728 49068412))) (.spT (.lf 41909696 41909696) (.lf 46107022 48820182))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 41629219 41629219) (.lf 52763429 52763429)) (.spT (.lf 41357746 41357746) (.lf 52447425 52447425))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41094891 41094891) (.lf 52141703 52141703)) (.spT (.lf 40840291 40840291) (.lf 51845828 51845828))) (.spC (.spT (.lf 40593603 40593603) (.lf 51559391 51559391)) (.spT (.lf 40354501 40354501) (.lf 51282004 51282004)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40122679 40122679) (.lf 51013299 51013299)) (.spT (.lf 39897846 39897846) (.lf 50752931 50752931))) (.spC (.spT (.lf 39679729 39679729) (.lf 50500571 50500571)) (.spT (.lf 39468065 39468065) (.lf 50255907 50255907)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39262608 39262608) (.lf 50018645 50018645)) (.spT (.lf 39063124 39063124) (.lf 49788504 49788504))) (.spC (.spT (.lf 38869389 38869389) (.lf 49565218 49565218)) (.spT (.lf 38681193 38681193) (.lf 49348534 49348534)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38498333 38498333) (.lf 49138213 49138213)) (.spT (.lf 38320618 38320618) (.lf 48934025 48934025))) (.spC (.spT (.lf 38147866 38147866) (.lf 48735753 48735753)) (.spT (.lf 37979902 37979902) (.lf 48543189 48543189)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37816562 37816562) (.lf 48356136 48356136)) (.spT (.lf 37657687 37657687) (.lf 48174404 48174404))) (.spC (.spT (.lf 37503127 37503127) (.lf 47997814 47997814)) (.spT (.lf 37352736 37352736) (.lf 47826194 47826194)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37206379 37206379) (.lf 47659380 47659380)) (.spT (.lf 37063923 37063923) (.lf 47497214 47497214))) (.spC (.spT (.lf 36925243 36925243) (.lf 47339548 47339548)) (.spT (.lf 36790217 36790217) (.lf 47186236 47186236)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_92_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36658732 36658732) (.lf 47037142 47037142)) (.spT (.lf 36530676 36530676) (.lf 46892135 46892135))) (.spC (.spT (.lf 36405945 36405945) (.lf 46751088 46751088)) (.spT (.lf 36284435 36284435) (.lf 46613879 46613879)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_92 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42273580 42273580) (.lf 46491324 49227008)) (.spT (.lf 42126208 42126208) (.lf 46332728 49068412))) (.spT (.lf 41909696 41909696) (.lf 46107022 48820182))) (.spC (.spT (.lf 41629219 41629219) (.lf 52763429 52763429)) (.spT (.lf 41357746 41357746) (.lf 52447425 52447425)))) (.spC (.spC (.spT (.lf 41094891 41094891) (.lf 52141703 52141703)) (.spT (.lf 40840291 40840291) (.lf 51845828 51845828))) (.spC (.spT (.lf 40593603 40593603) (.lf 51559391 51559391)) (.spT (.lf 40354501 40354501) (.lf 51282004 51282004))))) (.spC (.spC (.spC (.spT (.lf 40122679 40122679) (.lf 51013299 51013299)) (.spT (.lf 39897846 39897846) (.lf 50752931 50752931))) (.spC (.spT (.lf 39679729 39679729) (.lf 50500571 50500571)) (.spT (.lf 39468065 39468065) (.lf 50255907 50255907)))) (.spC (.spC (.spT (.lf 39262608 39262608) (.lf 50018645 50018645)) (.spT (.lf 39063124 39063124) (.lf 49788504 49788504))) (.spC (.spT (.lf 38869389 38869389) (.lf 49565218 49565218)) (.spT (.lf 38681193 38681193) (.lf 49348534 49348534)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38498333 38498333) (.lf 49138213 49138213)) (.spT (.lf 38320618 38320618) (.lf 48934025 48934025))) (.spC (.spT (.lf 38147866 38147866) (.lf 48735753 48735753)) (.spT (.lf 37979902 37979902) (.lf 48543189 48543189)))) (.spC (.spC (.spT (.lf 37816562 37816562) (.lf 48356136 48356136)) (.spT (.lf 37657687 37657687) (.lf 48174404 48174404))) (.spC (.spT (.lf 37503127 37503127) (.lf 47997814 47997814)) (.spT (.lf 37352736 37352736) (.lf 47826194 47826194))))) (.spC (.spC (.spC (.spT (.lf 37206379 37206379) (.lf 47659380 47659380)) (.spT (.lf 37063923 37063923) (.lf 47497214 47497214))) (.spC (.spT (.lf 36925243 36925243) (.lf 47339548 47339548)) (.spT (.lf 36790217 36790217) (.lf 47186236 47186236)))) (.spC (.spC (.spT (.lf 36658732 36658732) (.lf 47037142 47037142)) (.spT (.lf 36530676 36530676) (.lf 46892135 46892135))) (.spC (.spT (.lf 36405945 36405945) (.lf 46751088 46751088)) (.spT (.lf 36284435 36284435) (.lf 46613879 46613879))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B1a_sub_92_p0 c4_B1a_sub_92_p1) c4_B1a_sub_92_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B1a_sub_92_p3 c4_B1a_sub_92_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B1a_sub_92_p5 c4_B1a_sub_92_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B1a_sub_92_p7 c4_B1a_sub_92_p8)))

private theorem c4_B1a_sub_93_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36166052 36166052) (.lf 46480394 46480394)) (.spT (.lf 36050700 36050700) (.lf 46350521 46350521))) (.spC (.spT (.lf 35938291 35938291) (.lf 46224153 46224153)) (.spT (.lf 35828738 35828738) (.lf 46101188 46101188)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35721960 35721960) (.lf 45981527 45981527)) (.spT (.lf 35617876 35617876) (.lf 45865075 45865075))) (.spC (.spT (.lf 35516410 35516410) (.lf 45751742 45751742)) (.spT (.lf 35417489 35417489) (.lf 45641441 45641441)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35321043 35321043) (.lf 45534086 45534086)) (.spT (.lf 35227003 35227003) (.lf 45429597 45429597))) (.spC (.spT (.lf 35135303 35135303) (.lf 45327896 45327896)) (.spT (.lf 35045882 35045882) (.lf 45228908 45228908)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34958677 34958677) (.lf 45132561 45132561)) (.spT (.lf 34873631 34873631) (.lf 45038784 45038784))) (.spC (.spT (.lf 34790687 34790687) (.lf 44947511 44947511)) (.spT (.lf 34709791 34709791) (.lf 44858676 44858676)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34630890 34630890) (.lf 44772217 44772217)) (.spT (.lf 34553933 34553933) (.lf 44688073 44688073))) (.spC (.spT (.lf 34478871 34478871) (.lf 44606187 44606187)) (.spT (.lf 34405658 34405658) (.lf 44526502 44526502)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34334247 34334247) (.lf 44448964 44448964)) (.spT (.lf 34264595 34264595) (.lf 44373520 44373520))) (.spC (.spT (.lf 34196658 34196658) (.lf 44300119 44300119)) (.spT (.lf 34130395 34130395) (.lf 44228712 44228712)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34065767 34065767) (.lf 44159252 44159252)) (.spT (.lf 34002735 34002735) (.lf 44091693 44091693))) (.spC (.spT (.lf 33941262 33941262) (.lf 44025991 44025991)) (.spT (.lf 33881312 33881312) (.lf 43962101 43962101)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_93_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32808120 34762331) (.lf 43899984 43899984)) (.spT (.lf 32760084 34696346) (.lf 43839598 43839598))) (.spC (.spT (.lf 32654773 34572993) (.lf 43780905 43780905)) (.spT (.lf 32696225 34523094) (.lf 43723866 43723866)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_93 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36166052 36166052) (.lf 46480394 46480394)) (.spT (.lf 36050700 36050700) (.lf 46350521 46350521))) (.spC (.spT (.lf 35938291 35938291) (.lf 46224153 46224153)) (.spT (.lf 35828738 35828738) (.lf 46101188 46101188)))) (.spC (.spC (.spT (.lf 35721960 35721960) (.lf 45981527 45981527)) (.spT (.lf 35617876 35617876) (.lf 45865075 45865075))) (.spC (.spT (.lf 35516410 35516410) (.lf 45751742 45751742)) (.spT (.lf 35417489 35417489) (.lf 45641441 45641441))))) (.spC (.spC (.spC (.spT (.lf 35321043 35321043) (.lf 45534086 45534086)) (.spT (.lf 35227003 35227003) (.lf 45429597 45429597))) (.spC (.spT (.lf 35135303 35135303) (.lf 45327896 45327896)) (.spT (.lf 35045882 35045882) (.lf 45228908 45228908)))) (.spC (.spC (.spT (.lf 34958677 34958677) (.lf 45132561 45132561)) (.spT (.lf 34873631 34873631) (.lf 45038784 45038784))) (.spC (.spT (.lf 34790687 34790687) (.lf 44947511 44947511)) (.spT (.lf 34709791 34709791) (.lf 44858676 44858676)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34630890 34630890) (.lf 44772217 44772217)) (.spT (.lf 34553933 34553933) (.lf 44688073 44688073))) (.spC (.spT (.lf 34478871 34478871) (.lf 44606187 44606187)) (.spT (.lf 34405658 34405658) (.lf 44526502 44526502)))) (.spC (.spC (.spT (.lf 34334247 34334247) (.lf 44448964 44448964)) (.spT (.lf 34264595 34264595) (.lf 44373520 44373520))) (.spC (.spT (.lf 34196658 34196658) (.lf 44300119 44300119)) (.spT (.lf 34130395 34130395) (.lf 44228712 44228712))))) (.spC (.spC (.spC (.spT (.lf 34065767 34065767) (.lf 44159252 44159252)) (.spT (.lf 34002735 34002735) (.lf 44091693 44091693))) (.spC (.spT (.lf 33941262 33941262) (.lf 44025991 44025991)) (.spT (.lf 33881312 33881312) (.lf 43962101 43962101)))) (.spC (.spC (.spT (.lf 32808120 34762331) (.lf 43899984 43899984)) (.spT (.lf 32760084 34696346) (.lf 43839598 43839598))) (.spC (.spT (.lf 32654773 34572993) (.lf 43780905 43780905)) (.spT (.lf 32696225 34523094) (.lf 43723866 43723866))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B1a_sub_93_p0 c4_B1a_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B1a_sub_93_p2 c4_B1a_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B1a_sub_93_p4 c4_B1a_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B1a_sub_93_p6 c4_B1a_sub_93_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9908226 9908226) (.lf 10843011 11448317)) (.spT (.lf 9895830 9895830) (.lf 10832422 11437728))) (.spC (.lf 15719771 16620477) (.lf 15719771 16620477))) (.spT (.spC (.spT (.lf 9883484 9883484) (.lf 10821864 11427443)) (.spT (.lf 9871188 9871188) (.lf 10811296 11411590))) (.spC (.lf 15689114 16589516) (.lf 15689114 16589516)))) (.spC (.spT (.lf 21239798 21239798) (.lf 23048868 24372544)) (.spT (.lf 21213129 21213129) (.lf 23026360 24350035)))) (.spT (.spC (.spT (.spC (.spT (.lf 9858940 9858940) (.lf 10795405 11398309)) (.spT (.lf 9846742 9846742) (.lf 10784852 11387756))) (.spC (.lf 15666054 16558071) (.lf 15666054 16558071))) (.spT (.spC (.spT (.lf 9834592 9834592) (.lf 10774443 11372341)) (.spT (.lf 9822490 9822490) (.lf 10763911 11361809))) (.spC (.lf 15635634 16527350) (.lf 15635634 16527350)))) (.spC (.spT (.lf 21186735 21186735) (.lf 22995884 24321289)) (.spT (.lf 21160612 21160612) (.lf 22973362 24287505))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9810436 9810436) (.lf 12328383 12328383)) (.spT (.lf 9798431 9798431) (.lf 12316188 12316188))) (.spC (.lf 15627847 16511363) (.spT (.lf 14833945 14833945) (.lf 15627847 16503733)))) (.spT (.spC (.spT (.lf 9786472 9786472) (.lf 12304044 12304044)) (.spT (.lf 9774561 9774561) (.lf 12291951 12291951))) (.spC (.lf 15582329 16465395) (.lf 15582329 16465395)))) (.spC (.spT (.lf 21134759 21134759) (.lf 22962270 24255649)) (.spT (.lf 21109171 21109171) (.lf 22939802 24233181)))) (.spT (.spC (.spT (.spC (.spT (.lf 9762697 9762697) (.lf 12279910 12279910)) (.spT (.lf 9750880 9750880) (.lf 12267919 12267919))) (.spC (.lf 15559415 16443080) (.lf 15559415 16443080))) (.spT (.spC (.spT (.lf 9739109 9739109) (.lf 12255979 12255979)) (.spT (.lf 9727385 9727385) (.lf 12244089 12244089))) (.spC (.spT (.lf 14772849 14772849) (.lf 15565217 16433299)) (.spT (.lf 14760794 14760794) (.lf 15557613 16425695))))) (.spC (.spT (.lf 21083846 21083846) (.lf 22917466 24210018)) (.spT (.lf 21058781 21058781) (.lf 22895064 24187616)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42273580 42273580) (.lf 46491324 49227008)) (.spT (.lf 42126208 42126208) (.lf 46332728 49068412))) (.spT (.lf 41909696 41909696) (.lf 46107022 48820182))) (.spC (.spT (.lf 41629219 41629219) (.lf 52763429 52763429)) (.spT (.lf 41357746 41357746) (.lf 52447425 52447425)))) (.spC (.spC (.spT (.lf 41094891 41094891) (.lf 52141703 52141703)) (.spT (.lf 40840291 40840291) (.lf 51845828 51845828))) (.spC (.spT (.lf 40593603 40593603) (.lf 51559391 51559391)) (.spT (.lf 40354501 40354501) (.lf 51282004 51282004))))) (.spC (.spC (.spC (.spT (.lf 40122679 40122679) (.lf 51013299 51013299)) (.spT (.lf 39897846 39897846) (.lf 50752931 50752931))) (.spC (.spT (.lf 39679729 39679729) (.lf 50500571 50500571)) (.spT (.lf 39468065 39468065) (.lf 50255907 50255907)))) (.spC (.spC (.spT (.lf 39262608 39262608) (.lf 50018645 50018645)) (.spT (.lf 39063124 39063124) (.lf 49788504 49788504))) (.spC (.spT (.lf 38869389 38869389) (.lf 49565218 49565218)) (.spT (.lf 38681193 38681193) (.lf 49348534 49348534)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38498333 38498333) (.lf 49138213 49138213)) (.spT (.lf 38320618 38320618) (.lf 48934025 48934025))) (.spC (.spT (.lf 38147866 38147866) (.lf 48735753 48735753)) (.spT (.lf 37979902 37979902) (.lf 48543189 48543189)))) (.spC (.spC (.spT (.lf 37816562 37816562) (.lf 48356136 48356136)) (.spT (.lf 37657687 37657687) (.lf 48174404 48174404))) (.spC (.spT (.lf 37503127 37503127) (.lf 47997814 47997814)) (.spT (.lf 37352736 37352736) (.lf 47826194 47826194))))) (.spC (.spC (.spC (.spT (.lf 37206379 37206379) (.lf 47659380 47659380)) (.spT (.lf 37063923 37063923) (.lf 47497214 47497214))) (.spC (.spT (.lf 36925243 36925243) (.lf 47339548 47339548)) (.spT (.lf 36790217 36790217) (.lf 47186236 47186236)))) (.spC (.spC (.spT (.lf 36658732 36658732) (.lf 47037142 47037142)) (.spT (.lf 36530676 36530676) (.lf 46892135 46892135))) (.spC (.spT (.lf 36405945 36405945) (.lf 46751088 46751088)) (.spT (.lf 36284435 36284435) (.lf 46613879 46613879))))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36166052 36166052) (.lf 46480394 46480394)) (.spT (.lf 36050700 36050700) (.lf 46350521 46350521))) (.spC (.spT (.lf 35938291 35938291) (.lf 46224153 46224153)) (.spT (.lf 35828738 35828738) (.lf 46101188 46101188)))) (.spC (.spC (.spT (.lf 35721960 35721960) (.lf 45981527 45981527)) (.spT (.lf 35617876 35617876) (.lf 45865075 45865075))) (.spC (.spT (.lf 35516410 35516410) (.lf 45751742 45751742)) (.spT (.lf 35417489 35417489) (.lf 45641441 45641441))))) (.spC (.spC (.spC (.spT (.lf 35321043 35321043) (.lf 45534086 45534086)) (.spT (.lf 35227003 35227003) (.lf 45429597 45429597))) (.spC (.spT (.lf 35135303 35135303) (.lf 45327896 45327896)) (.spT (.lf 35045882 35045882) (.lf 45228908 45228908)))) (.spC (.spC (.spT (.lf 34958677 34958677) (.lf 45132561 45132561)) (.spT (.lf 34873631 34873631) (.lf 45038784 45038784))) (.spC (.spT (.lf 34790687 34790687) (.lf 44947511 44947511)) (.spT (.lf 34709791 34709791) (.lf 44858676 44858676)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34630890 34630890) (.lf 44772217 44772217)) (.spT (.lf 34553933 34553933) (.lf 44688073 44688073))) (.spC (.spT (.lf 34478871 34478871) (.lf 44606187 44606187)) (.spT (.lf 34405658 34405658) (.lf 44526502 44526502)))) (.spC (.spC (.spT (.lf 34334247 34334247) (.lf 44448964 44448964)) (.spT (.lf 34264595 34264595) (.lf 44373520 44373520))) (.spC (.spT (.lf 34196658 34196658) (.lf 44300119 44300119)) (.spT (.lf 34130395 34130395) (.lf 44228712 44228712))))) (.spC (.spC (.spC (.spT (.lf 34065767 34065767) (.lf 44159252 44159252)) (.spT (.lf 34002735 34002735) (.lf 44091693 44091693))) (.spC (.spT (.lf 33941262 33941262) (.lf 44025991 44025991)) (.spT (.lf 33881312 33881312) (.lf 43962101 43962101)))) (.spC (.spC (.spT (.lf 32808120 34762331) (.lf 43899984 43899984)) (.spT (.lf 32760084 34696346) (.lf 43839598 43839598))) (.spC (.spT (.lf 32654773 34572993) (.lf 43780905 43780905)) (.spT (.lf 32696225 34523094) (.lf 43723866 43723866))))))) = true) :=
  ⟨c4_B1a_sub_91, c4_B1a_sub_92, c4_B1a_sub_93⟩
