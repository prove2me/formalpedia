-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:21.193956+00:00
-- url     : https://prove2.me/submissions/c9eda036-7594-46ba-b94d-69bfbb5d9686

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_119_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16919982 16919982) (.lf 22086042 22086042)) (.spT (.lf 16897874 16897874) (.lf 22065757 22065757))) (.spC (.spT (.lf 27252101 27252101) (.lf 28834150 30592385)) (.spT (.lf 27233640 27233640) (.lf 28820057 30578292)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spT (.lf 16293337 17278447) (.lf 22035588 22035588)) (.spT (.lf 27206228 27206228) (.lf 28834164 30636775))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16285378 17223021) (.lf 21995839 21995839)) (.spT (.lf 16245696 17211224) (.lf 21956628 21956628))) (.spC (.spT (.lf 27170193 27170193) (.lf 28763898 30511881)) (.spT (.lf 27134739 27134739) (.lf 28735809 30469746)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16213958 17135006) (.lf 21917946 21917946)) (.spT (.lf 16153754 17093284) (.lf 21879788 21879788))) (.spC (.spT (.lf 27099859 27099859) (.lf 28707691 30426680)) (.spT (.lf 27065545 27065545) (.lf 28679684 30384669)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16077980 17031983) (.lf 21842144 21842144)) (.spT (.lf 16046547 16982629) (.lf 21805009 21805009))) (.spC (.spT (.lf 27031789 27031789) (.lf 28651642 30360763)) (.spT (.lf 26998583 26998583) (.lf 28637673 30318854)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16023020 16946148) (.lf 21768376 21768376)) (.spT (.lf 15983825 16916388) (.lf 21732237 21732237))) (.spC (.spT (.lf 26965920 26965920) (.lf 28595577 30280916)) (.spT (.lf 26933793 26933793) (.lf 28567706 30253045)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15960492 16873580) (.lf 21696586 21696586)) (.spT (.lf 15913595 16836161) (.lf 21661417 21661417))) (.spC (.spT (.lf 26902195 26902195) (.lf 28539672 30212599)) (.spT (.lf 26871118 26871118) (.lf 28525778 30184810)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15897125 16807766) (.lf 21626722 21626722)) (.spT (.lf 15809738 16765407) (.lf 21592497 21592497))) (.spC (.spT (.lf 26840557 26840557) (.lf 28497961 30147299)) (.spT (.lf 26810505 26810505) (.lf 28484093 30133431)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15842865 16734279) (.lf 15842865 16734279)) (.lf 21558735 21558735)) (.spT (.spC (.lf 15811891 16703585) (.lf 15811891 16703585)) (.lf 21525429 21525429))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_119_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26780954 26780954) (.lf 28450766 30079605)) (.spT (.lf 26751900 26751900) (.lf 28423010 30051848))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_119 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16919982 16919982) (.lf 22086042 22086042)) (.spT (.lf 16897874 16897874) (.lf 22065757 22065757))) (.spC (.spT (.lf 27252101 27252101) (.lf 28834150 30592385)) (.spT (.lf 27233640 27233640) (.lf 28820057 30578292)))) (.spT (.spT (.lf 16293337 17278447) (.lf 22035588 22035588)) (.spT (.lf 27206228 27206228) (.lf 28834164 30636775)))) (.spT (.spC (.spT (.lf 16285378 17223021) (.lf 21995839 21995839)) (.spT (.lf 16245696 17211224) (.lf 21956628 21956628))) (.spC (.spT (.lf 27170193 27170193) (.lf 28763898 30511881)) (.spT (.lf 27134739 27134739) (.lf 28735809 30469746))))) (.spC (.spT (.spC (.spT (.lf 16213958 17135006) (.lf 21917946 21917946)) (.spT (.lf 16153754 17093284) (.lf 21879788 21879788))) (.spC (.spT (.lf 27099859 27099859) (.lf 28707691 30426680)) (.spT (.lf 27065545 27065545) (.lf 28679684 30384669)))) (.spT (.spC (.spT (.lf 16077980 17031983) (.lf 21842144 21842144)) (.spT (.lf 16046547 16982629) (.lf 21805009 21805009))) (.spC (.spT (.lf 27031789 27031789) (.lf 28651642 30360763)) (.spT (.lf 26998583 26998583) (.lf 28637673 30318854)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16023020 16946148) (.lf 21768376 21768376)) (.spT (.lf 15983825 16916388) (.lf 21732237 21732237))) (.spC (.spT (.lf 26965920 26965920) (.lf 28595577 30280916)) (.spT (.lf 26933793 26933793) (.lf 28567706 30253045)))) (.spT (.spC (.spT (.lf 15960492 16873580) (.lf 21696586 21696586)) (.spT (.lf 15913595 16836161) (.lf 21661417 21661417))) (.spC (.spT (.lf 26902195 26902195) (.lf 28539672 30212599)) (.spT (.lf 26871118 26871118) (.lf 28525778 30184810))))) (.spC (.spT (.spC (.spT (.lf 15897125 16807766) (.lf 21626722 21626722)) (.spT (.lf 15809738 16765407) (.lf 21592497 21592497))) (.spC (.spT (.lf 26840557 26840557) (.lf 28497961 30147299)) (.spT (.lf 26810505 26810505) (.lf 28484093 30133431)))) (.spT (.spC (.spT (.spC (.lf 15842865 16734279) (.lf 15842865 16734279)) (.lf 21558735 21558735)) (.spT (.spC (.lf 15811891 16703585) (.lf 15811891 16703585)) (.lf 21525429 21525429))) (.spC (.spT (.lf 26780954 26780954) (.lf 28450766 30079605)) (.spT (.lf 26751900 26751900) (.lf 28423010 30051848))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) c4_B1b_sub_119_p0 c4_B1b_sub_119_p1) c4_B1b_sub_119_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B1b_sub_119_p3 c4_B1b_sub_119_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B1b_sub_119_p5 c4_B1b_sub_119_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B1b_sub_119_p7 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_119_p8 c4_B1b_sub_119_p9))))

private theorem c4_B1b_sub_120_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15716370 16603859) (.lf 21492574 21492574)) (.spT (.spC (.lf 15693416 16563306) (.lf 15693416 16563306)) (.lf 21460165 21460165))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26723334 26723334) (.lf 28404491 30023567)) (.spT (.lf 26695252 26695252) (.lf 28390601 29995787))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15662794 16533531) (.lf 15662794 16533531)) (.lf 21428194 21428194)) (.spT (.spC (.lf 15639884 16501943) (.lf 15639884 16501943)) (.lf 21396658 21396658))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26667646 26667646) (.lf 28368751 29967528)) (.spT (.lf 26640512 26640512) (.lf 28341114 29939892))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15609427 16470113) (.spT (.lf 14796076 14796076) (.lf 15617049 16470113))) (.lf 21365549 21365549)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14777936 14777936) (.lf 15601805 16453838)) (.spT (.lf 14759889 14759889) (.lf 15586584 16431007))) (.lf 21334864 21334864)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26613844 26613844) (.lf 28335367 29913879)) (.spT (.lf 26587635 26587635) (.lf 28307723 29886235))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14741934 14741934) (.lf 15571340 16412824)) (.spT (.lf 14724072 14724072) (.lf 15556141 16397625))) (.lf 21304596 21304596)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14706301 14706301) (.lf 15533343 16376361)) (.spT (.lf 14688622 14688622) (.lf 15518174 16361192))) (.lf 21274741 21274741)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_120_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26561880 26561880) (.lf 28280025 29860432)) (.spT (.lf 26536574 26536574) (.lf 28266229 29832842))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_120 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 15716370 16603859) (.lf 21492574 21492574)) (.spT (.spC (.lf 15693416 16563306) (.lf 15693416 16563306)) (.lf 21460165 21460165))) (.spC (.spT (.lf 26723334 26723334) (.lf 28404491 30023567)) (.spT (.lf 26695252 26695252) (.lf 28390601 29995787)))) (.spT (.spC (.spT (.spC (.lf 15662794 16533531) (.lf 15662794 16533531)) (.lf 21428194 21428194)) (.spT (.spC (.lf 15639884 16501943) (.lf 15639884 16501943)) (.lf 21396658 21396658))) (.spC (.spT (.lf 26667646 26667646) (.lf 28368751 29967528)) (.spT (.lf 26640512 26640512) (.lf 28341114 29939892))))) (.spC (.spT (.spC (.spT (.spC (.lf 15609427 16470113) (.spT (.lf 14796076 14796076) (.lf 15617049 16470113))) (.lf 21365549 21365549)) (.spT (.spC (.spT (.lf 14777936 14777936) (.lf 15601805 16453838)) (.spT (.lf 14759889 14759889) (.lf 15586584 16431007))) (.lf 21334864 21334864))) (.spC (.spT (.lf 26613844 26613844) (.lf 28335367 29913879)) (.spT (.lf 26587635 26587635) (.lf 28307723 29886235)))) (.spT (.spC (.spT (.spC (.spT (.lf 14741934 14741934) (.lf 15571340 16412824)) (.spT (.lf 14724072 14724072) (.lf 15556141 16397625))) (.lf 21304596 21304596)) (.spT (.spC (.spT (.lf 14706301 14706301) (.lf 15533343 16376361)) (.spT (.lf 14688622 14688622) (.lf 15518174 16361192))) (.lf 21274741 21274741))) (.spC (.spT (.lf 26561880 26561880) (.lf 28280025 29860432)) (.spT (.lf 26536574 26536574) (.lf 28266229 29832842)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_120_p0 c4_B1b_sub_120_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_120_p2 c4_B1b_sub_120_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B1b_sub_120_p4 c4_B1b_sub_120_p5) c4_B1b_sub_120_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B1b_sub_120_p7 c4_B1b_sub_120_p8) c4_B1b_sub_120_p9)))

private theorem c4_B1b_sub_121_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14671032 14671032) (.lf 15500960 16338628)) (.spT (.lf 14653533 14653533) (.lf 15493387 16331056))) (.lf 21245293 21245293)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14636122 14636122) (.lf 15478331 16307423)) (.spT (.lf 14618801 14618801) (.lf 15455646 16284739))) (.lf 21216248 21216248)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26511711 26511711) (.lf 28246246 29803563)) (.spT (.lf 26487286 26487286) (.lf 28232433 29775938))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14601567 14601567) (.lf 15440557 16265376)) (.spT (.lf 14584421 14584421) (.lf 15433006 16250275))) (.lf 21187600 21187600)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14567362 14567362) (.lf 15410454 16234254)) (.spT (.lf 14550389 14550389) (.lf 15395376 16211636))) (.lf 21159345 21159345)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26463294 26463294) (.lf 28218702 29752864)) (.spT (.lf 26439730 26439730) (.lf 28204916 29725294))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14533502 14533502) (.lf 15385379 16199985)) (.spT (.lf 14516701 14516701) (.lf 15370398 16177514))) (.lf 21131478 21131478)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14499984 14499984) (.lf 15355402 16161398)) (.spT (.lf 14483352 14483352) (.lf 15340436 16146432))) (.lf 21103995 21103995)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26416588 26416588) (.lf 28177399 29699760)) (.spT (.lf 26393864 26393864) (.lf 28163641 29672243))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14466803 14466803) (.lf 15317979 16130938)) (.spT (.lf 14450338 14450338) (.lf 15310507 16108522))) (.lf 21076890 21076890)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p10 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14433956 14433956) (.lf 15295552 16093771)) (.spT (.lf 14417655 14417655) (.lf 15280629 16078848))) (.lf 21050160 21050160)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_121_p11 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26371554 26371554) (.lf 28149882 29644199)) (.spT (.lf 26349651 26349651) (.lf 28122419 29630467))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_121 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14671032 14671032) (.lf 15500960 16338628)) (.spT (.lf 14653533 14653533) (.lf 15493387 16331056))) (.lf 21245293 21245293)) (.spT (.spC (.spT (.lf 14636122 14636122) (.lf 15478331 16307423)) (.spT (.lf 14618801 14618801) (.lf 15455646 16284739))) (.lf 21216248 21216248))) (.spC (.spT (.lf 26511711 26511711) (.lf 28246246 29803563)) (.spT (.lf 26487286 26487286) (.lf 28232433 29775938)))) (.spT (.spC (.spT (.spC (.spT (.lf 14601567 14601567) (.lf 15440557 16265376)) (.spT (.lf 14584421 14584421) (.lf 15433006 16250275))) (.lf 21187600 21187600)) (.spT (.spC (.spT (.lf 14567362 14567362) (.lf 15410454 16234254)) (.spT (.lf 14550389 14550389) (.lf 15395376 16211636))) (.lf 21159345 21159345))) (.spC (.spT (.lf 26463294 26463294) (.lf 28218702 29752864)) (.spT (.lf 26439730 26439730) (.lf 28204916 29725294))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14533502 14533502) (.lf 15385379 16199985)) (.spT (.lf 14516701 14516701) (.lf 15370398 16177514))) (.lf 21131478 21131478)) (.spT (.spC (.spT (.lf 14499984 14499984) (.lf 15355402 16161398)) (.spT (.lf 14483352 14483352) (.lf 15340436 16146432))) (.lf 21103995 21103995))) (.spC (.spT (.lf 26416588 26416588) (.lf 28177399 29699760)) (.spT (.lf 26393864 26393864) (.lf 28163641 29672243)))) (.spT (.spC (.spT (.spC (.spT (.lf 14466803 14466803) (.lf 15317979 16130938)) (.spT (.lf 14450338 14450338) (.lf 15310507 16108522))) (.lf 21076890 21076890)) (.spT (.spC (.spT (.lf 14433956 14433956) (.lf 15295552 16093771)) (.spT (.lf 14417655 14417655) (.lf 15280629 16078848))) (.lf 21050160 21050160))) (.spC (.spT (.lf 26371554 26371554) (.lf 28149882 29644199)) (.spT (.lf 26349651 26349651) (.lf 28122419 29630467)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B1b_sub_121_p0 c4_B1b_sub_121_p1) c4_B1b_sub_121_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B1b_sub_121_p3 c4_B1b_sub_121_p4) c4_B1b_sub_121_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B1b_sub_121_p6 c4_B1b_sub_121_p7) c4_B1b_sub_121_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B1b_sub_121_p9 c4_B1b_sub_121_p10) c4_B1b_sub_121_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16919982 16919982) (.lf 22086042 22086042)) (.spT (.lf 16897874 16897874) (.lf 22065757 22065757))) (.spC (.spT (.lf 27252101 27252101) (.lf 28834150 30592385)) (.spT (.lf 27233640 27233640) (.lf 28820057 30578292)))) (.spT (.spT (.lf 16293337 17278447) (.lf 22035588 22035588)) (.spT (.lf 27206228 27206228) (.lf 28834164 30636775)))) (.spT (.spC (.spT (.lf 16285378 17223021) (.lf 21995839 21995839)) (.spT (.lf 16245696 17211224) (.lf 21956628 21956628))) (.spC (.spT (.lf 27170193 27170193) (.lf 28763898 30511881)) (.spT (.lf 27134739 27134739) (.lf 28735809 30469746))))) (.spC (.spT (.spC (.spT (.lf 16213958 17135006) (.lf 21917946 21917946)) (.spT (.lf 16153754 17093284) (.lf 21879788 21879788))) (.spC (.spT (.lf 27099859 27099859) (.lf 28707691 30426680)) (.spT (.lf 27065545 27065545) (.lf 28679684 30384669)))) (.spT (.spC (.spT (.lf 16077980 17031983) (.lf 21842144 21842144)) (.spT (.lf 16046547 16982629) (.lf 21805009 21805009))) (.spC (.spT (.lf 27031789 27031789) (.lf 28651642 30360763)) (.spT (.lf 26998583 26998583) (.lf 28637673 30318854)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16023020 16946148) (.lf 21768376 21768376)) (.spT (.lf 15983825 16916388) (.lf 21732237 21732237))) (.spC (.spT (.lf 26965920 26965920) (.lf 28595577 30280916)) (.spT (.lf 26933793 26933793) (.lf 28567706 30253045)))) (.spT (.spC (.spT (.lf 15960492 16873580) (.lf 21696586 21696586)) (.spT (.lf 15913595 16836161) (.lf 21661417 21661417))) (.spC (.spT (.lf 26902195 26902195) (.lf 28539672 30212599)) (.spT (.lf 26871118 26871118) (.lf 28525778 30184810))))) (.spC (.spT (.spC (.spT (.lf 15897125 16807766) (.lf 21626722 21626722)) (.spT (.lf 15809738 16765407) (.lf 21592497 21592497))) (.spC (.spT (.lf 26840557 26840557) (.lf 28497961 30147299)) (.spT (.lf 26810505 26810505) (.lf 28484093 30133431)))) (.spT (.spC (.spT (.spC (.lf 15842865 16734279) (.lf 15842865 16734279)) (.lf 21558735 21558735)) (.spT (.spC (.lf 15811891 16703585) (.lf 15811891 16703585)) (.lf 21525429 21525429))) (.spC (.spT (.lf 26780954 26780954) (.lf 28450766 30079605)) (.spT (.lf 26751900 26751900) (.lf 28423010 30051848))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 15716370 16603859) (.lf 21492574 21492574)) (.spT (.spC (.lf 15693416 16563306) (.lf 15693416 16563306)) (.lf 21460165 21460165))) (.spC (.spT (.lf 26723334 26723334) (.lf 28404491 30023567)) (.spT (.lf 26695252 26695252) (.lf 28390601 29995787)))) (.spT (.spC (.spT (.spC (.lf 15662794 16533531) (.lf 15662794 16533531)) (.lf 21428194 21428194)) (.spT (.spC (.lf 15639884 16501943) (.lf 15639884 16501943)) (.lf 21396658 21396658))) (.spC (.spT (.lf 26667646 26667646) (.lf 28368751 29967528)) (.spT (.lf 26640512 26640512) (.lf 28341114 29939892))))) (.spC (.spT (.spC (.spT (.spC (.lf 15609427 16470113) (.spT (.lf 14796076 14796076) (.lf 15617049 16470113))) (.lf 21365549 21365549)) (.spT (.spC (.spT (.lf 14777936 14777936) (.lf 15601805 16453838)) (.spT (.lf 14759889 14759889) (.lf 15586584 16431007))) (.lf 21334864 21334864))) (.spC (.spT (.lf 26613844 26613844) (.lf 28335367 29913879)) (.spT (.lf 26587635 26587635) (.lf 28307723 29886235)))) (.spT (.spC (.spT (.spC (.spT (.lf 14741934 14741934) (.lf 15571340 16412824)) (.spT (.lf 14724072 14724072) (.lf 15556141 16397625))) (.lf 21304596 21304596)) (.spT (.spC (.spT (.lf 14706301 14706301) (.lf 15533343 16376361)) (.spT (.lf 14688622 14688622) (.lf 15518174 16361192))) (.lf 21274741 21274741))) (.spC (.spT (.lf 26561880 26561880) (.lf 28280025 29860432)) (.spT (.lf 26536574 26536574) (.lf 28266229 29832842)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14671032 14671032) (.lf 15500960 16338628)) (.spT (.lf 14653533 14653533) (.lf 15493387 16331056))) (.lf 21245293 21245293)) (.spT (.spC (.spT (.lf 14636122 14636122) (.lf 15478331 16307423)) (.spT (.lf 14618801 14618801) (.lf 15455646 16284739))) (.lf 21216248 21216248))) (.spC (.spT (.lf 26511711 26511711) (.lf 28246246 29803563)) (.spT (.lf 26487286 26487286) (.lf 28232433 29775938)))) (.spT (.spC (.spT (.spC (.spT (.lf 14601567 14601567) (.lf 15440557 16265376)) (.spT (.lf 14584421 14584421) (.lf 15433006 16250275))) (.lf 21187600 21187600)) (.spT (.spC (.spT (.lf 14567362 14567362) (.lf 15410454 16234254)) (.spT (.lf 14550389 14550389) (.lf 15395376 16211636))) (.lf 21159345 21159345))) (.spC (.spT (.lf 26463294 26463294) (.lf 28218702 29752864)) (.spT (.lf 26439730 26439730) (.lf 28204916 29725294))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14533502 14533502) (.lf 15385379 16199985)) (.spT (.lf 14516701 14516701) (.lf 15370398 16177514))) (.lf 21131478 21131478)) (.spT (.spC (.spT (.lf 14499984 14499984) (.lf 15355402 16161398)) (.spT (.lf 14483352 14483352) (.lf 15340436 16146432))) (.lf 21103995 21103995))) (.spC (.spT (.lf 26416588 26416588) (.lf 28177399 29699760)) (.spT (.lf 26393864 26393864) (.lf 28163641 29672243)))) (.spT (.spC (.spT (.spC (.spT (.lf 14466803 14466803) (.lf 15317979 16130938)) (.spT (.lf 14450338 14450338) (.lf 15310507 16108522))) (.lf 21076890 21076890)) (.spT (.spC (.spT (.lf 14433956 14433956) (.lf 15295552 16093771)) (.spT (.lf 14417655 14417655) (.lf 15280629 16078848))) (.lf 21050160 21050160))) (.spC (.spT (.lf 26371554 26371554) (.lf 28149882 29644199)) (.spT (.lf 26349651 26349651) (.lf 28122419 29630467)))))) = true) :=
  ⟨c4_B1b_sub_119, c4_B1b_sub_120, c4_B1b_sub_121⟩
